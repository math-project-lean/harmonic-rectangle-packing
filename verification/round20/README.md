# Verifying the reciprocal rectangle packing

This directory accompanies the proof in [English](../../output/pdf/packing_en.pdf) and [Korean](../../output/pdf/packing_ko.pdf). In this guide the working directory is the repository root. This guide covers the 112-bit construction in the paper. For the 80-bit Lean construction see the [English overview](../../README.en.md).

## Two ways to check the result

With Python 3.11 or later, the quick check needs only the standard library.

```text
python -B verification/round20/run.py
```

It reconstructs the 1,999-tile rational seed from the cut trace. It checks the SHA-256 digest of the uncompressed height ledger, recomputes every 16-bin bound from the data, verifies the exact integers printed in the paper, and checks 47 strict scalar inequalities. The quick check relies on the stored ledger for the geometry beyond the seed.

The full replay builds the ledger from scratch. It also requires a 64-bit C++20 compiler with unsigned 128-bit arithmetic and checked multiplication. The development runs used GCC 13.2.0 on x86-64 Windows. Keep assertions enabled. There are no downloads or network requests.

```text
python -B verification/round20/run.py --full
```

The compiler defaults to `g++`. To choose another compatible compiler use `--compiler` followed by its executable name or path. Run time is hardware-dependent. Allow tens of minutes and several GiB of free RAM. The program processes more than eight billion labels with one simulation thread. It reports the next label periodically. Runtime files stay in a new `temp/round_20/replay_*` directory.

The main sign of success is `Full geometric replay passed.` The complete replay builds the seed, compiles and runs `check.cpp`, and checks the SHA-256 digest of the recomputed ledger before testing its exact numerical consequences. The natural-language proof of the infinite continuation is in Sections 1–8 of the paper. No finite execution is used as evidence of empirical convergence.

## What the programs check

| File | Role |
| --- | --- |
| `make_seed.py` | An exact rational guillotine packing of labels 1 through 1,999. Produces `cuts.txt`, `seed.txt` and a small table of integer choices for the later construction. |
| `check.cpp` | Geometric replay of labels 2,000 through 8,589,934,591. Checks the local fits before each cut. Uses the staggered grid partition of Section 9.2, with no approximation of the actual tiles. Generates the complete nonempty-bin table. |
| `certificate.py` | Independent replay of the seed cuts and arbitrary-precision checks of the interface including the actual maximum, the prospective ends and the bounds on the reservoir. |
| `bounds.py` | Exact rational arithmetic and integer bounds for roots in the scalar estimates in the proof. |
| `run.py` | Entry point for quick checks and rebuilding the full geometry. |

The integer table of cut choices in `coeff.txt` is only a deterministic heuristic. Its approximation quality is immaterial. The safety of a proposed cut is decided by the bounds on its actual sides. The ledger never replaces a true side length with a rounded tile dimension.

## Ledger format

Data are in [certificates/round20](../../certificates/round20/). All text in the data files is ASCII. `bins.tsv.xz` is an XZ stream of LF-terminated, whitespace-separated decimal integers. Despite the historical filename, the delimiter is a single space.

* The first line contains `J M 112 auxiliary_long auxiliary_short x_lo x_hi y_lo y_hi`. The two auxiliary sums are the bounds for the initial end pieces. The last four integers enclose the sides of the main reservoir.
* The other lines contain `j count W_j H_j R_j S_j`, with exactly one line per nonempty bin. The length scale is Q = 2^112 for both the first line and these sums. Section 9.3 defines the sums. Missing bins have zero weight.
* `result.json` records the exact arithmetic as integers and rational strings. The field `presentation_only` contains decimal approximations for readability. None participates in the verdict.
* `cuts.txt` gives the host identifier, rotation bit and cutting direction for each seed label. The input rectangle has identifier 0, and nonempty children get sequential identifiers, right before upper.
* `seed.txt` lists the ordered, enclosed rectangles from that replay. The main reservoir comes first. The other entries are the initial queue.
* The area cross-check and counts in `geometry.txt` can be compared with the last lines of the executable output. The area test is redundant. Exact coverage follows from the partitions, including all the interior cells of every grid.

The SHA-256 of the uncompressed ledger is
`b90c4a091615dca786d1feead11879afc428634c3280264fcd30a2495afbf5af`.

## Rebuilding the papers

The prebuilt PDFs are in `output/pdf/`. To produce source figures, install ReportLab separately if needed. In an empty directory such as `temp/round_20/typeset`, copy the four files from `manuscript/round20/`. Run the following commands there.

```text
python -B figures.py
python -B profile.py ../../../certificates/round20
pdflatex -interaction=nonstopmode -halt-on-error packing_en.tex
pdflatex -interaction=nonstopmode -halt-on-error packing_en.tex
xelatex -interaction=nonstopmode -halt-on-error packing_ko.tex
xelatex -interaction=nonstopmode -halt-on-error packing_ko.tex
```

The Korean version uses ko.TeX, TeX Gyre Pagella and Heros, HCR Batang and Malgun Gothic. Substitute installed Hangul fonts in the preamble if necessary. Only the typesetting steps require these fonts or TeX.
