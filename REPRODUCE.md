# Scalar-input small-time controllability in four dimensions

The manuscript is `scalar-stlc.tex` with six inputs in `sections/`. The compiled 14-page paper is `output/pdf/scalar-stlc.pdf`. The package includes all project files needed for an offline build once the dependencies are present.

## Reproduce the paper

The reference environment used CPython 3.14.4 on Linux, the packages listed in `requirements.txt`, and pdfTeX 1.40.28 from TeX Live 2025 (Debian), with Latin Modern and the packages specified in the preamble. Use a separate environment for these dependencies if needed. From the extracted package directory run

```sh
sha256sum -c SHA256SUMS
python3 -B reproduce.py
sha256sum -c SHA256SUMS
```

The first check verifies the archive contents. The build regenerates the vector figure, runs the checks below and invokes pdfLaTeX three times with shell escape disabled, a fixed date and an input-derived trailer ID. It checks the final log and internal PDF destinations. The second checksum check also compares the rebuilt paper, figure and test log with the supplied ones. TeX, font or library versions can affect file bytes.

To regenerate the ZIP after a complete build, run `python3 -B package.py`. This refreshes the internal checksums and writes `output/stlc4-scalar-finite-jet.zip` with a fixed file list, timestamps and permissions. Check the existing manifest before repackaging.

## What the checks cover

- `checks/identities.py` uses SymPy to verify the moment coordinates, bracket directions, exact loop identities, two weights, input-set constants and constant-piece algebra.
- `checks/finite_loops.py` evaluates both meshes by floating-point quadrature in scaled coordinates. It illustrates their size and local joining errors.
- `checks/ball_mesh.py` evaluates bounds on the same two finite loops by a separate method using 256-bit Arb real balls. It works with exponential-polynomial sequences, solves the terminal recurrence by finite differences and sums weighted powers algebraically. It checks those operations by direct summation on a short mesh. The upper bound on positive cost overestimates the extra outward segments of the endpoint mesh. The lower bound on negative cost retains only the main intervals and the final return.
- `checks/profile_plot.py` draws Figure 1. The combined output is in `output/checks.txt`.

For the finite tests, \(T=1/8,\ a=3/100,\ L=8192,\ b=ae^{-L}\). Each reflected loop must take less than \(0.121\) time. The interval check requires half-height divided by \(b^9\) below \(-1470811\) for \(2^{25}\) endpoint cells and below \(-2035031\) for \(2^{19}\) interval cells. These computations cover concrete loops. The paper supplies the all-time, all-input and asymptotic arguments.
