# Packing all reciprocal rectangles into the unit square

[한국어](README.md) · [English paper](output/pdf/packing_en.pdf) · [Korean paper](output/pdf/packing_ko.pdf) · [TeX](manuscript/round20/packing_en.tex) · [Lean theorems](lean/HR/Solved.lean)

**Theorem.** For every positive integer $n$, take one rectangle with sides $1/n$ and $1/(n+1)$. All these rectangles fit simultaneously in the closed unit square, with pairwise disjoint interiors. Quarter turns and boundary contact are allowed.

The total area is $\sum_{n\ge1} 1/(n(n+1))=1$. The complement of the union of the interiors has Lebesgue measure zero. The theorem makes no assertion of pointwise coverage.

## How the construction works

After the first $N$ rectangles the remaining area is exactly $1/(N+1)$. That area can be fragmented into gaps too thin to hold the next rectangle. The proof keeps track of the distribution of their heights.

![A staggered grid of tiles 10 through 21 with an enlarged internal gap](figures/grid.png)

*An example from Section 9. The small opening between four tiles is itself a rectangle. The construction accounts for every such opening.*

The first 1,999 cuts use rational arithmetic. The construction then reserves groups of labels for staggered grids. At $2^{33}-1$ tiles the checker certifies bounds on the total widths in every window of sixteen height bins and on the pieces at the ends of the rows. Rounding the allocations of labels controls the gaps created in the next generation as well. [Induction](lean/HR/Extension.lean) gives arbitrarily long finite packings. [Compactness](lean/HR/Limit.lean) gives one packing of the entire sequence.

Sections 1–8 of the paper establish the continuation argument. Section 9 verifies the initial conditions. The paper uses 112-bit intervals and 771 grids. The Lean development uses a different witness with 80-bit intervals and 772 grids, meeting the same sufficient conditions. The two computations have different numerical totals.

## What Lean checks

The two statements are proved in [HR/Solved.lean](lean/HR/Solved.lean). The second states the result using the original numbering, actual closed rectangles and Lebesgue measure.

```lean
import HR.Solved

#check HarmonicPacking.unit_square_packing
#check HarmonicPacking.one_based_packing
#print axioms HarmonicPacking.unit_square_packing
#print axioms HarmonicPacking.one_based_packing
```

- [Original definitions](lean/HarmonicPacking.lean) and [geometric equivalence](lean/HR/Geometry.lean).
- [Soundness of the finite checker](lean/HR/FrameProof.lean) and [the reduction to a closed Boolean](lean/HR/Conclusion.lean). These and the infinite argument use only `propext`, `Classical.choice` and `Quot.sound`.
- [One finite evaluation](lean/HR/Evaluated.lean) uses `native_decide`. **The final theorems additionally trust Lean's compiler and runtime for this one calculation.** The C++ output and the saved logs are not proof inputs.
- [Theorem types and axioms](lean/receipts/final_theorems.log) · [Axiom audit](lean/receipts/Solved-axioms.txt) · [Kernel replay](lean/receipts/Solved-kernel.txt) · [Evaluation record](lean/receipts/evaluation.json).

The audit inspected 3,208 declarations in 86 modules. It replayed 3,189 logical declarations and matched 19 compiler-generated recursion helpers to their originals. Kernel replay leaves the native evaluation axiom in place.

## Reproduction

Run commands from the repository root using Python 3.11 or later without `-O`. The quick check requires only the standard library.

```sh
python -B verify.py
```

It checks the paper's saved ledger and 47 scalar inequalities, validates Lean sources against the recorded hashes, regenerates the proof inputs in memory and compares the two recorded 80-bit runs at all 772 grids. This quick check does not rerun the full packing or the Lean proofs.

To recompute the paper's finite geometry use `python -B verification/round20/run.py --full`. See the [compiler requirements and typesetting instructions](verification/round20/README.md).

For Lean, install the [pinned toolchain](lean-toolchain) with `leanc` and use the [locked dependencies](lake-manifest.json). Run `lake exe cache get` at the root. The following commands use the local package cache and produce objects in `lean/build/`.

| Command | Scope |
|---|---|
| `python -B lean/verify.py math` | Check the standard-axiom reduction and the geometric equivalence. |
| `python -B lean/verify.py build` | Compile the executable modules, run the native evaluation, build both final theorems and audit the entire dependency closure. |
| `python -B lean/verify.py check` | Reinspect an existing full build and its evaluation record. |

The source distribution contains no compiled Lean objects. The reference build used 64-bit Windows and Python 3.13.3. The finite Lean calculation alone took about 4 hours 27 minutes. A clean build takes additional time. The Python driver loads a library built from Lean-generated C for the finite computation. The default Lake library target covers the mathematical reduction without this evaluation.

This is a computer-assisted proof with reproducible records. We make no claim of peer review or priority.
