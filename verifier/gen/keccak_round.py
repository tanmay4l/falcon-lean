import hashlib, os
R = [0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39, 41,45,15,21,8, 18,2,61,56,14]  # rho offset by index x+5y
RC = [0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,0x000000000000808b,0x0000000080000001,
0x8000000080008081,0x8000000000008009,0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,
0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,
0x000000000000800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008]
M = (1 << 64) - 1
rot = lambda v, n: ((v << n) | (v >> (64 - n))) & M if n else v
# pi: B[y, 2x+3y] = rot(A[x,y]); bsrc[j] = (source index, offset) for destination index j = X + 5Y
bsrc = [None]*25
for x in range(5):
    for y in range(5):
        X, Y = y, (2*x + 3*y) % 5
        bsrc[X + 5*Y] = (x + 5*y, R[x + 5*y])
def round_(a, rc):
    c = [a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20] for x in range(5)]
    d = [c[(x-1)%5] ^ rot(c[(x+1)%5], 1) for x in range(5)]
    a = [a[i] ^ d[i % 5] for i in range(25)]
    b = [rot(a[s], o) for (s, o) in bsrc]
    out = [b[i] ^ ((~b[(i%5+1)%5 + 5*(i//5)] & M) & b[(i%5+2)%5 + 5*(i//5)]) for i in range(25)]
    out[0] ^= rc
    return out
def permute(a):
    for rc in RC: a = round_(a, rc)
    return a
def shake256(msg, n):
    st = bytearray(200)
    assert len(msg) < 136
    for i, b in enumerate(msg): st[i] ^= b
    st[len(msg)] ^= 0x1F; st[135] ^= 0x80
    out = b''
    while len(out) < n:
        lanes = permute([int.from_bytes(st[8*i:8*i+8], 'little') for i in range(25)])
        st = bytearray(b''.join(l.to_bytes(8, 'little') for l in lanes))
        out += bytes(st[:136])
    return out[:n]
for L in [0, 1, 40, 72, 135]:
    m = os.urandom(L)
    assert shake256(m, 600) == hashlib.shake_256(m).digest(600), L
print('python mirror matches hashlib shake_256')
# Emit the Lean round (FalconVerifierLean/Shake.lean `keccakRound`), streaming so few values are live at once (what
# lean-svm's register allocator handles best): θ's column parities from memory, ρ and π into the work buffer `b`, then χ
# (and ι) row by row back into the state. lean-svm has no bitwise NOT, so ~b is b ^ all-ones.
L=['/-- One Keccak-f[1600] round on the 25 lanes at `st` (lane x + 5y at st + 8(x + 5y)), round constant `rc`, using the',
   '    200 bytes at `b` for the lanes after ρ and π. -/',
   '@[noinline] def keccakRound (st b : Ptr) (rc : UInt64) : SolanaM Unit := do']
for x in range(5):
    L.append(f'  let c{x} := (← loadU64 st {8*x}) ^^^ (← loadU64 st {8*(x+5)}) ^^^ (← loadU64 st {8*(x+10)}) ^^^ (← loadU64 st {8*(x+15)}) ^^^ (← loadU64 st {8*(x+20)})')
for x in range(5):
    L.append(f'  let d{x} := c{(x-1)%5} ^^^ rotl c{(x+1)%5} 1')
for j,(s_,o) in enumerate(bsrc):
    e=f'(← loadU64 st {8*s_}) ^^^ d{s_%5}'
    L.append(f'  storeU64 b {8*j} (rotl ({e}) {o})' if o else f'  storeU64 b {8*j} ({e})')
for y in range(5):
    for x in range(5):
        L.append(f'  let e{x} ← loadU64 b {8*(x+5*y)}')
    for x in range(5):
        v=f'e{x} ^^^ ((e{(x+1)%5} ^^^ 0xFFFFFFFFFFFFFFFF) &&& e{(x+2)%5})'
        if y==0 and x==0: v=f'({v}) ^^^ rc'
        L.append(f'  storeU64 st {8*(x+5*y)} ({v})')
print('\n'.join(L))
