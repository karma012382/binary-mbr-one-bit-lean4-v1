# Binary MBR codes with one bit per helper

Kangsu Kim · KΛRMA Research · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · [KARMA082@proton.me](mailto:KARMA082@proton.me)

Version 1.0.1 | 30 December 2026

Read the [paper](MANUSCRIPT.pdf) or its [Markdown edition](MANUSCRIPT.md). The [LaTeX source](MANUSCRIPT.tex) includes the appendices.

For a binary linear exact-repair code with all surviving nodes helping and one bit per helper, put $c=n-k$. Projecting away the edges of any anchor of size $c-2$ gives

$$
n\le 2^{c-1}+c-1 \qquad(c\ge4).
$$

For $c=4$ the eight-node construction cannot be extended. At nine nodes the results exclude a seven-cycle, an eight-cycle, a nine-cycle and a regular action of $C_3\times C_3$. The unrestricted existence question remains open.

## Reproduce the integer checks

Run these commands separately in this directory with Python 3.10 or later. The programs use the standard library.

~~~sh
python -I -B -X utf8 verify.py
python -I -B -X utf8 verify.py --force-fail
~~~

The first command returns 0 with `FloatOps=0 AstDiv=0 BAD=0`. The second changes a check bit in memory and returns 1 with `BAD=3`. It leaves the files unchanged.

## Check the formal statements

Use Lean 4.35.0 with `leanchecker`, `leanexport` and `nanoda_bin` in its toolchain directory. With that toolchain installed, run

~~~sh
python -I -B -X utf8 check_lean.py
~~~

The script compiles three modules in a temporary directory and inspects 46 named declarations. It replays the export and runs the checker nanoda with an empty list of permitted axioms. The development contains 19 theorems on edge tests and explicit codes and seven arithmetic theorems. The length implication is conditional on the geometric counting hypotheses. See Appendix C for the precise scope.

## Rebuild and verify the files

For reproducible PDF output use pdfLaTeX with `SOURCE_DATE_EPOCH=1798502400`, `FORCE_SOURCE_DATE=1` and `TZ=UTC`. Use an empty output directory for each run. The supplied PDF was built with MiKTeX pdfTeX 1.40.28. The SHA-256 manifest covers all distributed files except itself.

~~~sh
pdflatex -halt-on-error -output-directory=out MANUSCRIPT.tex
sha256sum -c SHA256SUMS.txt
~~~

Create the directory `out` before running pdfLaTeX. The [release notes](RELEASE_NOTES.md) summarize the scope.

## Contact

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm
