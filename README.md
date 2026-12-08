# lts-ports-lean

117 Lean 4 proofs of statements from [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(pinned at `9097e2f9`, Lean v4.33.1, Mathlib v4.33.1), **declared ports, not solved by the submitter**.

Each proof was first written by someone else on [Left to Solve](https://github.com/lefttosolve2/open-math-agents)
(Apache License 2.0). Each file in `LtsPorts/` starts with a header naming the original author, the permanent link to the
original file, the licence, and the only change made: names starting with `OMA` and the isitsolved template theorem `solution` are renamed under `LtsPort.<module>` so that every
file has its own names. The proofs themselves are unchanged. Each one was also accepted by the checker of
[isitsolved.com](https://isitsolved.com/lean) as a one-file submission (account ChaloupeMusic, same declared-port header).

The point of this repository is to give those proofs a build-from-source receipt on isitsolved:
`lake build` compiles all of them against the pinned formal-conjectures, and every file contains one theorem
`LtsPort.<module>.ported_proof` stating the original conjecture exactly.

Licence: Apache License 2.0 (see `LICENSE`). Credit for the mathematics belongs to the original authors named in each file.
