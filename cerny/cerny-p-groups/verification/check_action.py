"""Finite regression tests for the nonregular example. The general proof is on paper."""
from itertools import product

for p in [2, 3, 5, 7, 11, 13]:
    seen = set()
    for i, s, t in product(range(p), repeat=3):
        j = (s-t) % p
        assert 1 + t + (p-1) + j + i <= 4*p-3
        result = []
        for x, y in product(range(p), repeat=2):
            u, v = (x+1) % p, y
            v = (v + t*u) % p
            u = (u + p-1) % p
            v = (v + j*u) % p
            u = (u+i) % p
            assert (u,v) == ((x+i) % p,(y+s*x+t) % p)
            result.append(p*u+v)
        assert len(set(result)) == p**2
        seen.add(tuple(result))
    assert len(seen) == p**3
    print(f"p={p}  actions={len(seen)}  all positions checked")
