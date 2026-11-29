"""Audit the typed-prefix/rank-cut proof, with literal words.

Standard library only. No imports from earlier research programs. The
all-n result is the written proof, not an extrapolation from this audit.
Default is read-only; --record creates an immutable JSON evidence file.
"""
import argparse
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations, product
import json
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent


def image(s, f):
    return tuple(sorted({f[q] for q in s}))


def transformation(n, word, letters):
    f = tuple(range(n))
    for ch in word:
        a = letters[ord(ch)-97]
        f = tuple(a[x] for x in f)
    return f


def fibres(n, word, letters):
    f = transformation(n, word, letters)
    return {x: [q for q in range(n) if f[q] == x] for x in sorted(set(f))}


def subset_distances(letters):
    n = len(letters[0])
    states = [s for k in range(1, 5) for s in combinations(range(n), k)]
    reverse = {s: [] for s in states}
    for s in states:
        for a in letters:
            reverse[image(s, a)].append(s)
    d = {(q,): 0 for q in range(n)}
    queue = deque(d)
    while queue:
        s = queue.popleft()
        for prev in reverse[s]:
            if prev not in d:
                d[prev] = d[s]+1
                queue.append(prev)
    assert len(d) == len(states), 'Pair synchronization required'
    return d


def descending(s, d, letters):
    word = ''
    while len(s) > 1:
        for i, a in enumerate(letters):
            out = image(s, a)
            if d[out]+1 == d[s]:
                s, word = out, word+chr(97+i)
                break
        else:
            raise AssertionError('No decreasing distance edge')
    return word


def image_words(letters, horizon):
    full = tuple(range(len(letters[0])))
    words, queue = {full: ''}, deque([full])
    while queue:
        s = queue.popleft()
        if len(words[s]) == horizon:
            continue
        for i, a in enumerate(letters):
            out = image(s, a)
            if out not in words:
                words[out] = words[s]+chr(97+i)
                queue.append(out)
    return words


def minimum_rank_word(words):
    s = min(words, key=lambda x: (len(x), len(words[x]), words[x], x))
    return len(s), words[s]


def compress(s, letters):
    words, queue = {s: ''}, deque([s])
    while queue:
        x = queue.popleft()
        for i, a in enumerate(letters):
            out = image(x, a)
            w = words[x]+chr(97+i)
            if len(out) < len(s):
                return w
            if out not in words:
                words[out] = w
                queue.append(out)
    raise AssertionError('No compression')


def paths_from(root, letters):
    words, queue = {root: ''}, deque([root])
    while queue:
        x = queue.popleft()
        for i, a in enumerate(letters):
            y = a[x]
            if y not in words:
                words[y] = words[x]+chr(97+i)
                queue.append(y)
    return words


def complete_double_prefix(p, letters):
    n = len(letters[0])
    ff = fibres(n, p, letters)
    q = len(ff)
    assert q <= n-2 and max(map(len, ff.values())) <= 2
    heavy = tuple(x for x, pre in ff.items() if len(pre) == 2)
    assert len(heavy) == n-q >= 2
    v = compress(heavy, letters)
    assert len(v) <= comb(q+2, 2)
    word = p+v
    end = fibres(n, word, letters)
    assert max(map(len, end.values())) >= 4
    return dict(prefix=p, prefix_fibres=ff, double_images=list(heavy),
                suffix=v, word=word, final_fibres=end,
                actual_length=len(word), bound=len(p)+comb(q+2, 2))


def transported_pairs(prefix, root, target, horizon, rank, letters, d):
    n = len(letters[0])
    paths = paths_from(root, letters)
    assert len(paths) == n and rank >= 2
    good = {}
    for x, path in sorted(paths.items()):
        u = prefix+path
        weights = Counter(transformation(n, u, letters))
        assert len(u) <= horizon and len(weights) >= rank
        assert weights[x] >= target-1
        for y in weights:
            if y != x:
                pair = tuple(sorted((x, y)))
                assert weights[x]+weights[y] >= target
                good.setdefault(pair, u)
    degree = [sum(x in p for p in good) for x in range(n)]
    assert min(degree) >= rank-1
    pair = min(good, key=lambda p: (d[p], p))
    suffix = descending(pair, d, letters)
    assert len(suffix) <= comb(n, 2)-len(good)+1
    bound = F(n*(n-rank), 2)+1
    assert len(suffix) <= bound
    word = good[pair]+suffix
    assert max(Counter(transformation(n, word, letters)).values()) >= target
    assert len(word) <= horizon+bound
    return dict(good_pairs=len(good), degree=degree, pair=list(pair),
                prefix=good[pair], suffix=suffix, word=word,
                actual_length=len(word), bound=str(horizon+bound))


def audit_case(name, letters):
    n = len(letters[0])
    d = subset_distances(letters)
    best = {k: min((d[s], s) for s in d if len(s) == k) for k in (3, 4)}
    t, triple = best[3]
    t4, four = best[4]
    L = t+n-1
    words = image_words(letters, L)
    r, early = minimum_rank_word({s: w for s, w in words.items() if len(w) <= n})
    R, late = minimum_rank_word(words)
    sc = all(len(paths_from(q, letters)) == n for q in range(n))
    row = dict(name=name, letters=letters, n=n, strongly_connected=sc,
               T3=t, T4=t4, T4_word=descending(four, d, letters),
               r=r, R=R, L=L, early_word=early, late_word=late,
               reachable_images_in_horizon=len(words))
    assert t4 <= F(81, 242)*n*n+3*n+1
    assert r <= n-2
    if t > n:
        assert 2*r >= n and r >= 2
        row['early_typed_completion'] = complete_double_prefix(early, letters)
        assert t4 <= n+comb(r+2, 2)
        if r-R >= 2:
            split = min(len(late), t-1)
            p, v = late[:split], late[split:]
            q = len(set(transformation(n, p, letters)))
            rv = len(set(transformation(n, v, letters)))
            assert len(p) < t and len(v) <= n and rv >= r
            assert q <= R+n-rv <= R+n-r <= n-2
            completion = complete_double_prefix(p, letters)
            assert completion['actual_length'] <= t-1+comb(n-r+R+2, 2)
            row['timed_cut'] = dict(p=p, v=v, q=q, suffix_rank=rv,
                                    rank_bound=R+n-r,
                                    bound=t-1+comb(n-r+R+2, 2),
                                    original_late_fibres=fibres(n, late, letters),
                                    completion=completion)
    if sc:
        if r >= 2:
            i, root = next((i, x) for i, a in enumerate(letters)
                           for x, count in sorted(Counter(a).items()) if count >= 2)
            row['triple_pairs'] = transported_pairs(chr(97+i), root, 3, n, r, letters, d)
            assert t <= n+F(n*(n-r), 2)+1
        assert t4 <= t+n+F(n*(n-R), 2)
        if t4 > L:
            tw = descending(triple, d, letters)
            root = transformation(n, tw, letters)[triple[0]]
            row['four_pairs'] = transported_pairs(tw, root, 4, L, R, letters, d)
        # Check (3) by exact squaring; this is a finite regression only.
        gap = t+2*n*n+2*n-t4
        assert gap >= 0 and gap*gap >= 3*n**4
    return row


def exhaustive_rank_product():
    n = 4
    maps = list(product(range(n), repeat=n))
    count = heavy = 0
    for p in maps:
        weights = Counter(p)
        if max(weights.values()) > 2:
            continue
        q = len(weights)
        assert sum(v == 2 for v in weights.values()) == n-q
        for v in maps:
            R, rv = len({v[x] for x in p}), len(set(v))
            assert q <= R+n-rv
            if rv-R >= 2:
                assert q <= n-2 and sum(v == 2 for v in weights.values()) >= 2
                heavy += 1
            count += 1
    assert count == 52224
    return dict(n=n, map_pairs=count, cut_inequality_with_two_doubles=heavy)


def algebra():
    x, y, c = F(9, 11), F(17, 33), F(81, 242)
    assert x*x/2 == c
    assert (1-x)/2+(1-y)/2 == F(1, 3) < c
    assert (1-x)/2+(1-x+y)**2/2 == F(727, 2178) < c
    assert 1+3*x/2 == F(49, 22) < 3
    assert 1+3*(1-x+y)/2 == F(45, 22) < 3
    assert 4*(x-y) > 1
    assert F(5, 3)**2 < 3 < F(7, 4)**2  # 1/4 < beta < 1/3
    rank_cases = 0
    # Every integer rank pair, including ones no actual automaton realizes.
    # n<=128 is a finite algebra regression, not the all-n proof.
    for n in range(4, 129):
        target = c*n*n+3*n+1
        for r in range((n+1)//2, n-1):
            for R in range(1, r+1):
                if r < x*n:
                    b = n+F((r+2)*(r+1), 2)
                elif R >= y*n:
                    b = 2*n+F(n*(n-r), 2)+1+F(n*(n-R), 2)
                else:
                    assert r-R >= 2
                    q = n-r+R
                    b = n+F(n*(n-r), 2)+F((q+2)*(q+1), 2)
                assert b <= target, (n, r, R, b, target)
                rank_cases += 1
    return dict(coefficient=str(c), cutoffs=[str(x), str(y)],
                n_range=[4, 128], integer_rank_pairs=rank_cases)


def fixtures():
    out = {
        'K6': [[1,2,0,4,5,3],[0,3,2,1,4,1]],
        'six22': [[2,4,5,3,1,2],[3,0,2,5,4,1]],
        'Roman5': [[0,4,3,2,1],[2,1,4,3,2],[4,1,2,3,0]],
        'H5': [[1,0,3,4,2],[0,2,1,3,1]],
        'time4': [[0,2,1,1],[2,1,3,0]],
        'charge4': [[1,2,3,0],[1,2,0,1]],
        'generalized9': [[0,1,2,4,5,6,7,8,3],[3,4,5,1,0,2,8,0,7]],
        'tight10': [[1,2,6,4,5,3,7,8,9,0],[0,1,4,3,4,7,6,5,8,4]],
        'mixed10': [[1,2,6,4,7,3,5,8,9,0],[7,3,4,8,4,5,0,7,3,4]],
        'sink1': [[0,0,1,2,3,4], list(range(6))],
        'sink2': [[1,0,1,2,3,4],[0,0,2,3,4,5]],
        'sink3': [[1,2,0,2,3,4,5],[0,1,0,3,4,5,6]],
        'sink4': [[1,2,3,0,3,4],[0,1,2,0,4,5]],
    }
    for n in range(4, 13):
        out['C'+str(n)] = [list(range(1, n))+[0], list(range(n-1))+[0]]
    # Original Zhang maps, r=3, k=0,1,2, copied from the primary definition.
    for k in range(3):
        r, n = 3, 9+k
        a, b = [], []
        for i in range(2*r):
            b.append((i+1) % (2*r))
            a.append((9 if k else 0) if i == 1 else 2 if i == 4 else 8 if i == 5 else b[-1])
        for j in range(r):
            b.append(2*r+(j+1) % r)
            a.append((9 if k else 0) if j == 1 else 5 if j == 2 else b[-1])
        for j in range(k):
            b.append(9+j)
            a.append(0 if j == k-1 else 10+j)
        assert len(a) == len(b) == n
        out['Zhang3_'+str(k)] = [a, b]
    return out


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    rows = [audit_case(name, letters) for name, letters in sorted(fixtures().items())]
    result = dict(algebra=algebra(), rank_product=exhaustive_rank_product(), cases=rows)
    # JSON normalizes integer keys in the fibre dictionaries.
    result = json.loads(json.dumps(result))
    path = HERE/'typed_cut_audit.json'
    if args.record:
        assert not path.exists(), 'Do not overwrite recorded evidence'
        path.write_text(json.dumps(result, ensure_ascii=False, indent=2)+'\n')
    else:
        assert result == json.loads(path.read_text())
    print('PASS: exact rational branch coefficients and %d integer rank-pair cases.' %
          result['algebra']['integer_rank_pairs'])
    print('PASS: 52224 transformation pairs; literal rank-product inequality and double fibres.')
    print('PASS: %d automata; %d early typed completions; %d actual timed cuts.' %
          (len(rows), sum('early_typed_completion' in r for r in rows),
           sum('timed_cut' in r for r in rows)))
    print(json.dumps([dict(name=r['name'], n=r['n'], T3=r['T3'], T4=r['T4'],
                           r=r['r'], R=r['R'], cut=r.get('timed_cut', {}).get('p'))
                      for r in rows], sort_keys=True))
    print('Finite audits supplement the all-n proof; no unrestricted Cerny proof.')


if __name__ == '__main__':
    main()
