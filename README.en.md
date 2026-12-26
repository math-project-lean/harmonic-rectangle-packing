# Packing all reciprocal rectangles into the unit square

[한국어](README.md) · [English paper](output/pdf/packing_en.pdf) · [Korean paper](output/pdf/packing_ko.pdf) · [TeX](manuscript/round20/packing_en.tex) · [Final Lean theorems](pure30/receipts/Answer.lean)

**Theorem.** For each positive integer $n$, take one rectangle of sides $1/n$ and $1/(n+1)$. All these rectangles fit simultaneously in the closed unit square with pairwise disjoint interiors. Quarter turns and boundary contact are allowed.

$$
\sum_{n=1}^{\infty}\frac{1}{n(n+1)}
=\sum_{n=1}^{\infty}\left(\frac{1}{n}-\frac{1}{n+1}\right)=1.
$$

The complement of the union of the interiors has Lebesgue measure zero. Pointwise coverage is a stronger claim than the theorem makes.

## Pure Lean proof

The kernel checks the finite packing and the infinite continuation **without `native_decide`**. The [axiom report](pure30/receipts/P30Answer.log) lists only `propext`, `Classical.choice` and `Quot.sound`. External programs generate numerical inputs. The proof checks the claims about those inputs in Lean and assumes nothing about the correctness of the generators.

| Conclusion | Statement and proof |
|---|---|
| One packing satisfies the original coordinate conditions for every index. | [Definitions](lean/HarmonicPacking.lean) · [`HarmonicPacking.unit_square_packing`](pure30/receipts/Answer.lean) |
| With indices starting at one, the closed rectangles lie in the square, their interiors are disjoint and the uncovered area is zero. | [Geometric formulation](lean/HR/Geometry.lean) · [`HarmonicPacking.one_based_packing`](pure30/receipts/Answer.lean) |
| The same packing can be described by positions and rotation angles. | [`Mathoverflow34145.rectangles_pack_unit_square`](lean/P30/Angle.lean) · [Type and axioms](pure30/receipts/P30Angle.log) |

The [readable copy of the final step](pure30/receipts/Answer.lean) is byte-for-byte identical to the generated `lean/P30/Evidence/Answer.lean`. You can inspect it here before reconstructing the numerical inputs.

## How the construction works

After the first $N$ rectangles, the remaining area is exactly $1/(N+1)$. That area can be fragmented into gaps too thin to hold the next rectangle. The proof tracks the distribution of widths by height.

![A staggered grid of tiles 10 through 21 with an enlarged internal gap](figures/grid.png)

*An example from Section 9 of the paper. The opening between four tiles is itself a rectangle. The construction accounts for every such opening.*

1. **Finite packing.** After the [first 1,999 cuts](lean/HR/Start.lean), the construction places the remaining rectangles through index $2^{33}-1$. The pure Lean proof verifies local cuts and [balances the multisets of spaces and labels](lean/P30/Close.lean) to account for every rectangle exactly once.
2. **Continuation bounds.** The proof controls the total widths of rows in each window of sixteen height bins and bounds the pieces at the ends of the rows. [Checks at 360,448 starting positions](lean/P30/Roll.lean) and a bound for all subsequent windows establish the [conditions for continuation](lean/P30/Finish.lean).
3. **Infinite packing.** [Induction](lean/HR/Extension.lean) yields arbitrarily long finite packings. [Compactness](lean/HR/Limit.lean) gives a single packing of the entire sequence.

The [detailed proof guide in Korean](pure30/METHOD_KO.md) explains how the cut tables establish the initial conditions. Sections 1–8 of the [paper](output/pdf/packing_en.pdf) prove the continuation argument. Section 9 checks the paper's initial packing. The paper and the two Lean proofs use different finite witnesses for the same sufficient conditions.

## Reproduction

Run commands from the repository root with Python 3.11 or later, without `-O`. The **offline check** needs only the standard library.

```sh
python -B verify.py
```

This checks distribution hashes, generator inputs, the saved records of both Lean proofs and the paper's numerical checks. It skips the large reconstruction and all Lean compilation.

For a **fresh pure Lean build**, install the [pinned toolchain](lean-toolchain), NumPy and a C++20 g++ with `__int128` support. The first command below prepares the [pinned Mathlib](lakefile.toml) dependencies. The repository ships the generator and its inputs. Reconstruction produces 48 Lean files totalling 6.14 GB and checks them against the [reference hashes](pure30/evidence.sha256). Allow about 27 GB for the reconstruction and build, plus space for the libraries.

```sh
lake exe cache get
python -B -X utf8 pure30/reconstruct.py
python -B -X utf8 pure30/build.py --packages .lake/packages --jobs 5
```

| Separately measured step | Time | Reference record |
|---|---:|---|
| Reconstruct all 48 files and check their hashes | 3 min 29 s | [Reconstruction](pure30/receipts/reconstruction.json) |
| Build both original theorems from scratch | 19 min 13 s | [Build](pure30/receipts/run.json) |
| Build the rotation-angle corollary | 59 s | [Inspection](pure30/receipts/inspect.json) |
| Independently replay all 55 compilation units | 1 h 17 min 42 s | [Replay log](pure30/receipts/replay.log) |

The reference machine ran 64-bit Windows on 8 physical cores with about 32 GiB of RAM, using Lean 4.35.0-rc3. The 19-minute build started with prebuilt dependencies and no local proof objects. Times vary with hardware and load. Reduce `--jobs` if memory is limited. The reference driver reports exit code 2 if a successful build exceeds its 1,800-second timing target.

For an **optional independent replay**, use the run ID printed by the build in place of `RUN_ID`. This step also compiles the rotation-angle corollary on first use.

```sh
python -B -X utf8 pure30/audit.py replay RUN_ID --packages .lake/packages
```

The replay compares parent declarations and checks both types and bodies. It covers 34,368 logical declarations. The checker separately accounts for 19 compiler-generated recursion helpers. See the [checker](lean/P30/Audit.lean) and the [detailed reproduction guide in Korean](pure30/README_KO.md). To compare the reconstructed sources with the archived build and replay records without running Lean, use `python -B -X utf8 pure30/audit.py recorded`.

## Earlier proof and paper

The [original release](https://github.com/math-project-lean/harmonic-rectangle-packing/tree/990c1bce2aa3dcfcaae14fbdc4f5a60a48256f32) remains available. Both proof paths define the same theorem names. Build them separately.

| Property | Pure Lean proof | Earlier Lean proof |
|---|---|---|
| Finite computation | Kernel checks of cuts and aggregates | One `native_decide` evaluation |
| Dependencies beyond the three standard axioms | [None](pure30/receipts/P30Answer.log) | [One native evaluation axiom](lean/receipts/final_theorems.log) |
| Scope of timing | 19 min 13 s for both theorems | [About 4 h 27 min for the finite evaluation alone](lean/receipts/evaluation.json) |
| Final step | [P30.Evidence.answer](pure30/receipts/Answer.lean) | [HR.Solved](lean/HR/Solved.lean) |

Only the earlier proof additionally trusts the Lean compiler and runtime for [one finite evaluation](lean/HR/Evaluated.lean). Its [soundness proof](lean/HR/FrameProof.lean), [conditional reduction](lean/HR/Conclusion.lean), [axiom audit](lean/receipts/Solved-axioms.txt) and [kernel replay](lean/receipts/Solved-kernel.txt) are preserved. After preparing dependencies, run `python -B lean/verify.py build` to reproduce that version. Use `python -B lean/verify.py math` for its reduction alone or `python -B lean/verify.py check` to inspect existing objects.

To recompute the paper's finite geometry, run `python -B verification/round20/run.py --full`. See the [compiler requirements and typesetting instructions](verification/round20/README.md) and [distribution hashes](SHA256SUMS.txt).

This repository documents a computer-assisted proof. We make no claim of peer review or priority.
