# Build environment

All measurements in the paper were produced in the following environment.

## Lean / Mathlib

- Lean toolchain: **4.35.0** (pinned by the `lean-toolchain` file of the
  working project; the proofs are compiled with `lake env lean`, which
  selects this toolchain regardless of the system default).
- Mathlib: **v4.35.0**, used as a Lake dependency of the working project.
- Precompiled module files (oleans): obtained with `lake exe cache get`
  (8,643 files). See `logs/cache-get.log`.
- Working project layout: a Lake project that depends on Mathlib
  v4.35.0. The proof files in `lean/` are standalone files compiled
  against that project's environment; they are not part of a library
  target.

## Machine used for the original measurements

- Linux x86_64 (kernel 7.0.0-44-generic, Ubuntu-based VM).
- Compile times quoted in the paper are wall-clock times of
  `lake env lean <file>` on this machine, including import loading.

## Paper typesetting

- The paper PDF was typeset with pdfTeX (TeX Live 2026, TinyTeX
  distribution) from `paper.tex` in the parent project directory.

## Notes

- No GPU and no cloud compute were used. All work is CPU-only
  (Lean elaboration and kernel checking).
- The Mathlib checkout must be exactly v4.35.0: lemma names, file
  layout, and proof-term sizes are version-sensitive.
