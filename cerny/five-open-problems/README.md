# Lean proofs on automata and finite matrix semigroups

## Which version to read

These files accompany [the original three notes](https://doi.org/10.5281/zenodo.24707138). They preserve the original statements and source code.

* Start with [the expanded paper on automaton algebras](https://doi.org/10.5281/zenodo.25242807) for the development of the invariant-plane example and the obstruction to a simple synchronized algebra. This directory also preserves the original binary quasi-simple family.
* Read [the revised matrix mortality paper](https://doi.org/10.5281/zenodo.24784251) for the counterexample to the quadratic bound. It develops the same counterexample as the early note.
* The packing result in the original collection concerns a different question and remains separately relevant.

## Original declarations

These Lean proofs concern questions about synchronizing automata and finite matrix semigroups related to the Černý conjecture. The general conjecture is outside the scope of these proofs.

| Source question | Result | Main Lean declarations |
| --- | --- | --- |
| Venturi, [*Simplicity and irreducibility in circular automata*, Open Problem 5.3](https://arxiv.org/html/2511.16611v2) | A six-state simple circular synchronizing DFA has a nonzero proper invariant subspace on complex augmentation space and no invariant line. | `CircularPlane.full_cycle`, `simple`, `plane_invariant`, `plane_nontrivial`, `plane_proper`, `no_one_dimensional_submodule` |
| Rodaro and Venturi, [*The hereditariness problem for the Černý conjecture*, question following Example 7.11](https://arxiv.org/html/2509.17992v2) | There is a binary strongly connected quasi-simple synchronizing DFA for each even size at least four. | `QuasiSimpleFamily.examples`, `state_count` |
| Rodaro and Venturi, [Conjecture 7.15 in that arXiv version](https://arxiv.org/html/2509.17992v2) | For the strongly connected family the reset Rees quotient has no faithful complex matrix representation whose image spans a full matrix algebra. For the unrestricted wording, the authors' own Example 7.11 already supplies a three-state witness. | `QuasiSimpleFamily.no_faithful_full_matrix` |
| Rodaro, [*A bound for the length of the shortest reset words for semisimple synchronizing automata via the packing number*, Open Problem 1](https://doi.org/10.1007/s10801-018-0851-1) | For arbitrary synchronizing DFAs with at least two states, a reset word exists of length at most `floor((n-1)/(r-1)) * D(2,r,n)`. Here `r` is the former-rank. A reset word acts as zero on complex augmentation space and hence is a radical word. | `Cerny67.Rodaro.reset_packing_bound`, `zero_on_augmentation_of_reset`, `open_problem_one` |
| Kiefer and Ryzhikov, [*The asymptotic size of finite irreducible semigroups of rational matrices*, Section 2](https://arxiv.org/html/2601.01236v3#S2), also [STACS 2026](https://doi.org/10.4230/LIPIcs.STACS.2026.60) | Two rational generators yield a finite matrix monoid and exact cubic shortest zero-product length along dimensions `d = 6m`. The theorem for arbitrary finite rational matrix semigroups has no uniform quadratic bound. Historical attribution follows Kiefer and Ryzhikov. | `Cerny77.RationalFamily.rational_family`, `unbounded` |

Example 7.11 has a proper congruence, so its natural two-dimensional augmentation representation has an invariant line. It also has a nonconstant nonidentity transformation, whose action on augmentation space is nonscalar. Its algebra has dimension at least two and at most three, which rules out a full matrix algebra. The formal counterexample in this package addresses the stronger strongly connected setting.

## Minimum sink synchronizing automata

The [verification notes and source files](CernyOpenProblems/MinimumSinkAutomata/README.md) describe a three-state counterexample to uniqueness of a minimum sink automaton and the scope of the accompanying probe lemmas.

## Replay

With the Lean toolchain manager Elan installed, run from this directory:

```sh
lake exe cache get
lake build
lake env lean CernyOpenProblems.lean
```

The toolchain is Lean 4.35.0. The lockfile records the exact Mathlib and dependency commits. The entry point reports the assumptions used by the main theorems. These are drawn from `propext`, `Classical.choice`, and `Quot.sound`. Some imports of Mathlib use Lean's legacy file syntax and may emit a module-system warning during the build.

In Round 17 the word action uses left-to-right reading. A congruence stable under the two letters is stable under every word. The matrix statement explicitly encodes equality and multiplication in the reset Rees quotient using words. In Round 67 the hypothesis on `r` is that it lower-bounds every nonconstant word's rank, so it applies in particular to the former-rank. In Round 77 the finite set is the range over all words, including the empty word. Removing the empty word still gives a finite semigroup and preserves the shortest positive zero-product length.

Research and formalization prepared by Xinping Su with assistance from Codex. The source question labels refer to the cited versions.
