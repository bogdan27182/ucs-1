# Reproducing Section 8

Run these commands from the repository root. The full verification and the optional independent check use 64-bit Linux, Python 3.11 or later with the standard library, GCC with OpenMP, G++ with C++17, UBSan and the development files for GMP and MPFR. On Debian or Ubuntu the relevant packages are `python3`, `ca-certificates`, `build-essential`, `libgmp-dev` and `libmpfr-dev`.

## Full verification

~~~sh
python3 -ES code/verify.py
~~~

Leave assertions enabled. The program uses the available CPU affinity and creates temporary files, including executables, under the system temporary directory. If this directory is mounted with `noexec`, set `TMPDIR` to an executable scratch directory.

The driver checks the inventory and SHA-256 digests in [inputs.sha256](inputs.sha256) before it runs the following stages.

| Program | Part of the proof | Coverage |
| --- | --- | --- |
| [check_common.py](check_common.py) | Tail estimates, unmarked comparisons and inherited template pairs | 476 report bands, 985 moment bands, 15 unmarked intervals, 303 intervals grouped into 50 pair tests with 143,163,573 unordered pairs in total |
| [check_clocks.py](check_clocks.py) | Price and rectangle inequalities on $R$, with the clock offsets | 31 intervals in R1 and 180 in R2 through R7 |
| [check_more.py](check_more.py) | Price and rectangle inequalities on $M$, including the two splits | 79 intervals covering the 77 original intervals and 32 additional template collections |

The program [verify_price.py](verify_price.py) checks the price planes. [check_core.py](check_core.py) computes the lower bound at every rectangle corner using rational and fixed-point arithmetic. [pairs.py](pairs.py) checks all 32 additional collections with both the Shao–Zhou C++ verifier and the independent [C verifier](ten.c).

The driver recomputes the last fraction from the parameters of the proof. A successful full run ends with

~~~text
PASS  p_* >= 701604297/1735355000
~~~

## Optional checks

~~~sh
python3 -ES code/verify.py --inputs-only
python3 -ES code/verify.py --independent
~~~

The first command checks local files only. It needs no network access or compiler.

The second repeats the inherited pair comparison with [independent.py](independent.py) and [ten.c](ten.c). It uses the same shifted integer templates, with a separate comparison for each of the 303 intervals. This gives 420,490,010 unordered pairs. The C program uses MPFR and directed rounding for the logarithmic bounds. Neither optional command runs all three stages above.

## Inputs and provenance

The analytic reference is [Shao and Zhou, *A frequency bound above 0.4042 for union-closed families*, version 1](https://aixiv.online/html/2612.04396v1). Their [verification files](https://github.com/Puniru01/frankl-4042/tree/89ce975f63f5c2d6680535bca9ca1281b4c7088a) are a separate dependency. [upstream.py](upstream.py) fetches their file at that commit, checks the following digest before reading it and uses a temporary copy.

~~~text
d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c
~~~

For an offline run, pass `--source PATH` to the driver, where `PATH` points to a local copy of the authors' original certificate file. The same digest check applies.

* [refinements.txt](data/refinements.txt) gives the indices of the templates to use after bisecting the mesh in five intervals. An entry $j\ge0$ selects template $j$. An entry $-1-j$ also exchanges the two arms. The additive shift follows the selected template.
* [plain.json](data/plain.json) supplies the bases and multiplier vectors for the 15 unmarked intervals. [tail/](data/tail/) contains the report and moment data. The changes to the first intercept, the eleven lines and the reserve in the temporary verifier are listed in [upstream.py](upstream.py).
* The C++ test groups identical template matrices and grids, retaining every shift. [check_common.py](check_common.py) distributes the outer loop over disjoint row classes and checks how many pairs each worker processed. The extra C replay uses a different implementation.
* [rates.tsv](rates.tsv) lists all 290 interval bounds, rounded down to six decimal places in units of $10^{-6}$. The last column points to the exact input relative to this directory. The programs derive the bounds from those inputs before rounding.
* Each interval file begins with the mesh `V`. A band starts with `B`, followed by the price `P`, multipliers `A`, the plane data and the terminator `E`. For $M$, the adjacent `.info` file specifies the template collection, the parameter $\alpha$ and the two endpoints. Its last field is an estimate from the search and is ignored by the verifier.
