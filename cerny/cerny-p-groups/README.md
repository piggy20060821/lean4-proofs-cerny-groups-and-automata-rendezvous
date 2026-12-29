# Reset lengths for transitive p-group actions

Xinping Su · [ORCID](https://orcid.org/0009-0000-5308-3012) · Research revision, 29 December 2026

[Read the revision](paper/transitive-p-group-actions.pdf) · [TeX](paper/main.tex) · [Lean](CernyPGroups/TransitiveCost.lean) · [Kernel replay](verification/TransitiveCost.log)

If a finite p-group acts transitively on n ≥ 2 states of a synchronizing automaton, and **each group element is realized on all states at once** by a word of length at most D, the reset threshold is at most **1 + (n−2)(D + n/p)**. The further letters can have arbitrary rank. Only n/p−1 intermediate sizes may require the longer extension. Section 3 gives the elementary abelian specialization and a nonregular example on p² states. This result alone does not give a square bound when D is large.

[Cerny71.TransitiveCost.budget](CernyPGroups/TransitiveCost.lean) proves the estimate in its equivalent floor form. The substitutions for D and the worked example are paper proofs. Run `python3 verification/check_action.py` for finite tests of that example.

## Relation to the original preprint

[Every finite p-group is a Černý group](https://arxiv.org/abs/2612.02492v2) treats the regular case. [John Thompson, Theorem 1.2](https://hexagonmath.org/pdf/2611.01512v2#page=3) covers its square bound for arbitrary finite groups. The present revision develops the dependence on word length and the extension to transitive actions. It retains the acknowledgment to Benjamin Steinberg.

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

OpenAI Codex assisted with the mathematical argument, the manuscript and the formalization.
