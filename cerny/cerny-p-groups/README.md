# Every finite p-group is a Černý group

Author of the accompanying manuscript: xinping su.

Given a finite p-group of order n, use any generating set as translation letters in its regular action. Other letters may be arbitrary. If the automaton synchronizes, it has a reset word of length at most (n−1)². The entry point is [Cerny71.AllPGroups.labelled](CernyPGroups/AllPGroups.lean). Its conclusion constructs a word over the original alphabet. The trivial group is immediate by the empty word.

## Reproduce the proof

With Elan installed, run these commands from this directory. The toolchain file and Lake manifest select Lean 4.35.0 and its mathlib revision.

~~~sh
lake exe cache get
lake build
lake env lean CernyPGroups.lean
~~~

The last command prints the axiom dependencies of the labelled theorem. The checked build reports only propext, Classical.choice and Quot.sound.

The modular orbit argument is in [ModularOrbit.lean](CernyPGroups/ModularOrbit.lean). The expansion cost bounds are in [FastPrice.lean](CernyPGroups/FastPrice.lean) and [LongPrice.lean](CernyPGroups/LongPrice.lean). The diameter and amortization arguments are in [CayleyDiameter.lean](CernyPGroups/CayleyDiameter.lean) and [PGroupSquare.lean](CernyPGroups/PGroupSquare.lean). The full-cycle case uses the included single-cluster development.

OpenAI Codex assisted with the mathematical argument, the manuscript and the formalization.
