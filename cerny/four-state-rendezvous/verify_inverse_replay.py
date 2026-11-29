"""Read-only independent audit of recorded round38 words and T3/T4.

Uses inverse bitmask fibres and a backwards BFS from singletons. Does not
import the construction checker or use its forward subset distance table.
"""
from collections import deque
from fractions import Fraction
import json
from pathlib import Path


def size(mask):
    return bin(mask).count('1')


def inverse(mask, a):
    return sum(1 << q for q, out in enumerate(a) if mask & (1 << out))


def word_fibres(word, letters):
    answer = {}
    for out in range(len(letters[0])):
        mask = 1 << out
        for ch in reversed(word):
            mask = inverse(mask, letters[ord(ch)-97])
        if mask:
            answer[str(out)] = [q for q in range(len(letters[0])) if mask & (1 << q)]
    return answer


def inverse_rendezvous(letters):
    queue = deque((1 << q, 0) for q in range(len(letters[0])))
    seen = {mask for mask, _ in queue}
    hits = {}
    while queue:
        s, d = queue.popleft()
        for k in (3, 4):
            if size(s) >= k:
                hits.setdefault(k, d)
        if 4 in hits:
            return hits
        for a in letters:
            out = inverse(s, a)
            if out and out not in seen:
                seen.add(out)
                queue.append((out, d+1))
    raise AssertionError('No four-state merger')


def main():
    data = json.loads((Path(__file__).resolve().parent/'typed_cut_audit.json').read_text())
    words_checked = 0
    for row in data['cases']:
        n, letters = row['n'], row['letters']
        times = inverse_rendezvous(letters)
        assert times == {3: row['T3'], 4: row['T4']}, row['name']
        assert len(word_fibres(row['early_word'], letters)) == row['r']
        assert len(word_fibres(row['late_word'], letters)) == row['R']
        assert max(map(len, word_fibres(row['T4_word'], letters).values())) >= 4
        assert len(row['T4_word']) == row['T4']
        words_checked += 3
        completions = []
        if 'early_typed_completion' in row:
            completions.append(row['early_typed_completion'])
        if 'timed_cut' in row:
            cut = row['timed_cut']
            assert cut['p']+cut['v'] == row['late_word']
            assert len(cut['p']) < row['T3'] and len(cut['v']) <= n
            assert len(word_fibres(cut['p'], letters)) == cut['q']
            assert len(word_fibres(cut['v'], letters)) == cut['suffix_rank']
            assert word_fibres(row['late_word'], letters) == cut['original_late_fibres']
            assert cut['q'] <= cut['rank_bound'] == row['R']+n-row['r']
            completions.append(cut['completion'])
            words_checked += 3
        for c in completions:
            assert word_fibres(c['prefix'], letters) == c['prefix_fibres']
            assert word_fibres(c['word'], letters) == c['final_fibres']
            assert c['prefix']+c['suffix'] == c['word']
            assert len(c['word']) == c['actual_length'] <= c['bound']
            assert max(map(len, c['prefix_fibres'].values())) <= 2
            assert max(map(len, c['final_fibres'].values())) >= 4
            assert sorted(int(x) for x, pre in c['prefix_fibres'].items() if len(pre) == 2) == c['double_images']
            words_checked += 2
        for field, target in [('triple_pairs', 3), ('four_pairs', 4)]:
            if field in row:
                c = row[field]
                assert c['prefix']+c['suffix'] == c['word']
                assert len(c['word']) == c['actual_length'] <= Fraction(c['bound'])
                assert max(map(len, word_fibres(c['word'], letters).values())) >= target
                words_checked += 1
    print('PASS: independent inverse-bitmask BFS reproduces T3 and T4 on all25 automata.')
    print('PASS: %d inverse-word fibre reconstructions, saved cuts and actual completion costs.' % words_checked)
    print('This is independent code, not an independent human or formal proof review.')


if __name__ == '__main__':
    main()
