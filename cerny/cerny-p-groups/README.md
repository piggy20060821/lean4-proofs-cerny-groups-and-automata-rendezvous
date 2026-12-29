# Thompson’s reset bound for transitive p-group actions

Xinping Su · [ORCID](https://orcid.org/0009-0000-5308-3012) · Expository note · attribution corrected, 29 December 2026

[Read the corrected note](paper/transitive-p-group-actions.pdf) · [TeX](paper/main.tex) · [Lean](CernyPGroups/TransitiveCost.lean) · [Kernel replay](verification/TransitiveCost.log)

**Attribution correction.** [John Thompson’s Lean theorem](https://github.com/empath-nirvana/cerny-regular-clusters/blob/6ada23b4160cb8664a949b4fc0df6e8fb6845185/Cerny/Historical/PGroup/Extension.lean#L304-L325) in [commit 6ada23b](https://github.com/empath-nirvana/cerny-regular-clusters/commit/6ada23b4160cb8664a949b4fc0df6e8fb6845185), dated 30 November 2026, already proves the full transitive-action result below. See [the word-cost hypothesis](https://github.com/empath-nirvana/cerny-regular-clusters/blob/6ada23b4160cb8664a949b4fc0df6e8fb6845185/Cerny/Historical/PGroup/Extension.lean#L174-L175) and [the count of exceptional sizes](https://github.com/empath-nirvana/cerny-regular-clusters/blob/6ada23b4160cb8664a949b4fc0df6e8fb6845185/Cerny/Historical/PGroup/Extension.lean#L264-L290). His [historical note](https://github.com/empath-nirvana/cerny-regular-clusters/blob/4a50637ff8104272ece4eb07ddc585c41929c3ee/paper/pgroup_cerny.pdf), Proposition 4, gives the regular case. The first revision here cited only the regular-cluster theorem and missed the direct antecedent. This is a reproof and worked example. No priority is claimed.

If a finite p-group acts transitively on n ≥ 2 states of a synchronizing automaton, and **each group element is realized on all states at once** by a word of length at most D, the reset threshold is at most **1 + (n−2)(D + n/p)**. The further letters can have arbitrary rank. Only n/p−1 intermediate sizes may require the longer extension. Section 3 gives the elementary abelian specialization and a nonregular example on p² states. This result alone does not give a square bound when D is large.

[Cerny71.TransitiveCost.budget](CernyPGroups/TransitiveCost.lean) proves the estimate in its equivalent floor form. The substitutions for D and the worked example are paper proofs. Run `python3 verification/check_action.py` for finite tests of that example.

## Original regular-action preprint

[Corrected PDF](paper/regular/Every-finite-p-group-is-a-Cerny-group.pdf) · [TeX](paper/regular/main.tex) · [Original arXiv record](https://arxiv.org/abs/2612.02492)

These files document one project. The transitive-action note is a companion exposition and shares the extension lemmas with this preprint. The first three references in the corrected paper give Thompson’s finite p-group theorem, his regular-cluster theorem and his transitive-action Lean theorem. Section 4 compares the pairing argument with his count of exceptional sizes. No priority is claimed.

[Every finite p-group is a Černý group](https://arxiv.org/abs/2612.02492v2) treats the regular case. [John Thompson, Theorem 1.2](https://hexagonmath.org/pdf/2611.01512v2#page=3) covers its square bound for arbitrary finite groups. Thompson’s p-group note also gives the noncyclic diameter calculation. The regular-action proof uses paired enlargements. The acknowledgment to Benjamin Steinberg is retained.

Given a finite p-group of order n, use any generating set as translation letters in its regular action. Other letters may be arbitrary. If the automaton synchronizes, it has a reset word of length at most (n−1)². The entry point is [Cerny71.AllPGroups.labelled](CernyPGroups/AllPGroups.lean). Its conclusion constructs a word over the original alphabet. The trivial group is immediate by the empty word.

## Reproduce the proof

With Elan installed, run these commands from this directory. The toolchain file and Lake manifest select Lean 4.35.0 and its mathlib revision.

~~~sh
lake exe cache get
lake build
lake env lean CernyPGroups.lean
~~~

The last command prints the axiom dependencies of both main theorems. The checked build reports only propext, Classical.choice and Quot.sound.

The modular orbit argument is in [ModularOrbit.lean](CernyPGroups/ModularOrbit.lean). The expansion cost bounds are in [FastPrice.lean](CernyPGroups/FastPrice.lean) and [LongPrice.lean](CernyPGroups/LongPrice.lean). The diameter and amortization arguments are in [CayleyDiameter.lean](CernyPGroups/CayleyDiameter.lean) and [PGroupSquare.lean](CernyPGroups/PGroupSquare.lean). The full-cycle case uses the included single-cluster development.

**AI assistance.** OpenAI Codex assisted with problem selection and mathematical arguments. It drafted the regular-action paper and most of the transitive-action note, wrote the local Lean proofs, ran the checks and helped correct the attribution. No human verification of the revisions or the Lean code is claimed.
