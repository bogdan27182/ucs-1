# An improved frequency bound for union-closed families

Supplementary material for the paper *An improved frequency bound for union-closed families* by Bogdan Dumitru.

Theorem A states that every finite union-closed family containing a nonempty set has an element whose frequency is at least

$$\frac{701604297}{1735355000} = 0.404300155875887\ldots > 0.4043.$$

The proof uses the analytic estimates of [Shao and Zhou, version 1](https://aixiv.online/html/2612.04396v1). The parameter $\rho$ in the proof is $344\cdot10^{-6}$.

| Directory | Contents |
| --- | --- |
| [code/](code/) | Verification programs, input data and instructions for the finite comparisons in Section 8 |
| [lean/](lean/) | Lean 4 proof of Theorem A from explicit bounds on the scores, with proofs of Lemma 3.1, the cost inequality (4.1), Proposition 5.2, Lemma 5.4 and Lemma 6.2 |

## Reproduce the finite comparisons

On 64-bit Linux with Python 3.11 or later, GCC, G++, OpenMP, UBSan and the GMP and MPFR development headers, run this from the repository root.

~~~sh
python3 -ES code/verify.py
~~~

The verifier checks the local files, fetches the [pinned Shao–Zhou dependency](https://github.com/Puniru01/frankl-4042/tree/89ce975f63f5c2d6680535bca9ca1281b4c7088a) and verifies its SHA-256 digest before use. It runs the checks in a temporary directory. No optimization solver is needed.

A successful full run ends with

~~~text
PASS  p_* >= 701604297/1735355000
~~~

See [the verification guide](code/README.md) for the separate C replay and the [table of 290 interval bounds](code/rates.tsv). The [Lean guide](lean/README.md) states the hypotheses of the formalized part.
