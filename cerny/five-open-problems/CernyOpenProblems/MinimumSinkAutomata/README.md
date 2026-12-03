# Minimum sink synchronizing automata

Lean source accompanying *Nonuniqueness and Exact Counts for Minimum Sink Synchronizing Automata*. The example answers the uniqueness question in Frigeri and Rodaro's [*Reset Sink Complexity of Regular Ideals*, Problem 4(II), p. 83](https://re.public.polimi.it/retrieve/e2832365-b692-4d42-b0c3-c19362dcae7f/pp-077-094.pdf#page=7). The problem also asks for an efficient minimization algorithm, which is outside this example's scope.

## What Lean checks

- [`MinimumSinkWitness.lean`](MinimumSinkWitness.lean) proves `Cerny98.MinimumSinkWitness.counterexample`. Two complete three-state automata over the same two labelled letters both have a sink and reset exactly the words with an `a` after the first position. Lean proves equality of the reset languages for all words, minimality among finite complete binary automata with that language, and nonisomorphism under letter-preserving state relabelling.
- [`LadderProbes.lean`](LadderProbes.lean) proves `Cerny98.LadderProbes.max_probe` and `Cerny98.LadderProbes.force`. These recover a maximum from the first successful suffix length and constrain the second letter from the probe answers for an already normalized chain.

The general chain normalization, sufficiency of the transition conditions, and exact count at arbitrary height are given by the manuscript's written proof.

## Reproduce the Lean checks

With [Elan](https://github.com/leanprover/elan) installed, run the commands below from `cerny/five-open-problems`. The package uses Lean `v4.35.0` and the lockfile pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`.

```sh
lake exe cache get
lake env lean -DwarningAsError=true CernyOpenProblems/MinimumSinkAutomata/MinimumSinkWitness.lean
lake env lean -DwarningAsError=true CernyOpenProblems/MinimumSinkAutomata/LadderProbes.lean
```

The declarations report only standard Lean axioms from `propext`, `Classical.choice`, and `Quot.sound`. The project's GitHub Actions build includes both modules through the package entry point.
