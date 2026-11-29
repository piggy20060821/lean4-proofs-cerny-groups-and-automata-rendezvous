# A rank-cut bound for the four-state rendezvous time

Author of the accompanying manuscript: xinping su.

For a complete synchronizing automaton on n ≥ 4 states over a finite alphabet, some four distinct states merge in at most (81/242)n² + 3n + 1 letters. The four states are chosen as part of the construction.

## Reproduce the checks

With Elan and Python 3 installed, run these commands from this directory.

~~~sh
lake exe cache get
lake build
python3 -B verify_typed_cut.py
python3 -B verify_inverse_replay.py
~~~

[FourStateRendezvous.lean](FourStateRendezvous.lean) proves the product-rank inequality, the cut on actual words, the double-fibre count and the numerical case split from its input inequalities. The manuscript supplies the pair counting, compression and sink-component arguments. The Python scripts use the standard library and the accompanying JSON fixture to check finite instances and replay witness words.

OpenAI Codex assisted with the mathematical argument, the manuscript, the formalization and the computational checks.
