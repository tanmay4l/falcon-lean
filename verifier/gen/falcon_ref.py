# Plain Falcon-512 verification with a prepared key, the algorithm the Lean verifier will use.
import hashlib
Q, N, L2_BOUND = 12289, 512, 34034726
def bitrev9(x): return int(f'{x:09b}'[::-1], 2)
PSI = next(p for p in range(2, Q) if pow(p, N, Q) == Q - 1)
PSI_INV = pow(PSI, Q - 2, Q); N_INV = pow(N, Q - 2, Q)
ZETAS = [pow(PSI, bitrev9(k), Q) for k in range(N)]
INV_ZETAS = [pow(PSI_INV, bitrev9(k), Q) for k in range(N)]
def ntt(r):
    r = list(r); k = 0; ln = N // 2
    while ln >= 1:
        for start in range(0, N, 2 * ln):
            k += 1; z = ZETAS[k]
            for j in range(start, start + ln):
                t = z * r[j + ln] % Q
                r[j + ln] = (r[j] - t) % Q; r[j] = (r[j] + t) % Q
        ln //= 2
    return r
def intt_noscale(r):
    r = list(r); ln = 1
    while ln < N:
        nblocks = N // (2 * ln)
        for b, start in enumerate(range(0, N, 2 * ln)):
            z = INV_ZETAS[nblocks + b]
            for j in range(start, start + ln):
                u, v = r[j], r[j + ln]
                r[j] = (u + v) % Q; r[j + ln] = (u - v) * z % Q
        ln *= 2
    return r
def decode_pubkey(pk):  # 897 bytes: header 0x09, then 512 coefficients of 14 bits, big-endian bit order
    assert pk[0] == 0x09 and len(pk) == 897
    bits = int.from_bytes(pk[1:], 'big'); total = 896 * 8
    return [(bits >> (total - 14 * (i + 1))) & 0x3FFF for i in range(N)]
def prepare(pk):
    return [x * N_INV % Q for x in ntt(decode_pubkey(pk))]
def decompress(buf):
    acc = acc_len = idx = 0; out = []
    for _ in range(N):
        if idx >= len(buf): return None
        acc = ((acc << 8) | buf[idx]) & 0xFFFFFFFFFFFFFFFF; idx += 1
        b = acc >> acc_len; s = b & 128; m = b & 127
        while True:
            if acc_len == 0:
                if idx >= len(buf): return None
                acc = ((acc << 8) | buf[idx]) & 0xFFFFFFFFFFFFFFFF; idx += 1; acc_len = 8
            acc_len -= 1
            if (acc >> acc_len) & 1: break
            m += 128
            if m >= 2048: return None
        if s and m == 0: return None
        out.append(-m if s else m)
    if acc & ((1 << acc_len) - 1): return None
    if any(buf[idx:]): return None
    return out
def hash_to_point(nonce, msg):
    out = []; stream = hashlib.shake_256(nonce + msg).digest(2 * 2000); i = 0
    while len(out) < N:
        w = (stream[i] << 8) | stream[i + 1]; i += 2
        if w < 5 * Q: out.append(w % Q)
    return out
def verify(prepared, msg, sig):  # sig: 666 bytes, header 0x39 (0x30 + logn), nonce 40, compressed s2
    if sig[0] != 0x39: return False
    s2 = decompress(sig[41:])
    if s2 is None: return False
    c = hash_to_point(sig[1:41], msg)
    prod = intt_noscale([a * b % Q for a, b in zip(ntt([x % Q for x in s2]), prepared)])
    norm = 0
    for ci, pi, s in zip(c, prod, s2):
        s1 = (ci - pi) % Q
        if s1 > Q // 2: s1 = Q - s1
        norm += s1 * s1 + s * s
    return norm <= L2_BOUND
