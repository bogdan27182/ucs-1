# Scalar inequalities in Lean 4

This project formalizes the final deduction of Theorem A from an explicit hypothesis called `Estimates`. It also proves three scalar inequalities used in the argument. The entropy estimates for union-closed families and the computational verification in Section 8 remain outside Lean.

## Build and inspect

The project uses Lean 4.33.1. The Lake manifest pins Mathlib to commit `0df444a360eaa60ab8c11dca51a86af692955474`. With Lean and Lake installed, run the following from the repository root.

~~~sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
~~~

[Audit.lean](Audit.lean) prints the definition of `Estimates`, the theorem statements and their axiom dependencies. All six proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## What is formalized

The declarations are in the `Frequency344` namespace in [Frequency344.lean](Frequency344.lean).

| Declaration | Statement |
| --- | --- |
| `reserve` | The unmarked weight is at least 0.084745 and the mixing identity holds. |
| `clock_average` | The four lower bounds with the specified offsets have nonnegative weighted average. |
| `endpoint_interpolation` | The product of two affine interpolants with opposite prescribed endpoint orderings satisfies the bound used in the price proof. |
| `thinning_limit` | The entropy estimates for a given thinning parameter imply $t\le 1388284/1388628$. |
| `frequency_of_estimates` | If the estimates hold whenever $0<t\le1$ and $t p_*\le0.4042$, then $p_*\ge 701604297/1735355000$. |
| `threshold` | This fraction is strictly greater than 0.4043. |
