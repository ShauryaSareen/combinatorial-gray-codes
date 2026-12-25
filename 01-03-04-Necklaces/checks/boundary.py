"""Independent counterexample searches. No import from the path generator."""
from itertools import product

if not __debug__:
    raise RuntimeError("This check requires Python assertions.")


def rotate(mask, shift, n):
    return ((mask << shift) & ((1 << n) - 1)) | (mask >> (n - shift))


def interfaces(n):
    # In an odd alphabet the two allowed positive corner digits have opposite
    # parity. A residual bit indicates the larger one. Enumerate invariant
    # intersections on both sides directly, without choosing a repair orbit.
    all_bits = (1 << n) - 1
    fix = [tuple(s for s in range(1, n) if rotate(y, s, n) == y)
           for y in range(1 << n)]
    total = impossible = internal = 0
    for y in range(1, 1 << n):
        changes = y
        while changes:
            d = changes & -changes
            changes ^= d
            x = y ^ d
            assert not (fix[x] and fix[y])
            possible = set()
            r = x
            while True:
                if all(rotate(r, s, n) == r for s in fix[x] + fix[y]):
                    possible.add((x.bit_count() - r.bit_count()) % 2)
                if len(possible) == 2 or not r:
                    break
                r = (r - 1) & x
            orbit = {rotate(d, s, n) for s in (0,) + fix[y]}
            one_orbit = sum(orbit) == y
            assert possible == ({0} if one_orbit else {0, 1}), (n, x, y, possible)
            total += 1
            impossible += 1 not in possible
            internal += 1 not in possible and x != 0 and y != all_bits
    assert total == n * (1 << (n-1))
    assert internal == n * sum(n % i == 0 for i in range(2, n))
    print("binary interfaces", n, total, impossible, internal)


def separation(n, b):
    # A pair differing in one position must share a deletion signature.
    seen = set()
    periodic = 0
    for w in product(range(b), repeat=n):
        if not any(w[s:] + w[:s] == w for s in range(1, n)):
            continue
        periodic += 1
        for i in range(n):
            key = i, w[:i] + w[i+1:]
            assert key not in seen, (n, b, key)
            seen.add(key)
    print("periodic signatures", n, b, periodic, len(seen))


for n in range(1, 16, 2):
    interfaces(n)
for b, cutoff in [(2, 16), (3, 10), (4, 8)]:
    for n in range(2, cutoff + 1):
        separation(n, b)
