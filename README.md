# Reproducibility package

Companion package to the paper "Proof Compression in Lean 4:
Quadratic Reciprocity via Unconnected Library Components" (Furoku,
alphaXiv 2611.proof-compression-quadratic-reciprocity-lean4).

## Contents

- `ENVIRONMENT.md` — build environment (versions, how the oleans were
  obtained, machine).
- `lean/` — the verified Lean sources.
  - `QR_Eisenstein.lean` — the Eisenstein connection (`qr_eisenstein`).
  - `Zolotarev.lean` — Zolotarev's lemma (`zolotarev`, `zolotarev_int`).
  - `ZolotarevQR.lean` — Zolotarev's lemma (concatenated copy) plus the
    derivation of reciprocity (`qr_zolotarev`).
  - `JacobiViaEisenstein.lean` — the Jacobi-symbol theory on the
    Eisenstein route (`jacobiSymE.quadratic_reciprocity` and support).
  - `Veklych.lean` — Veklych's one-page proof formalized
    (`qr_veklych`); an independent route using neither Gauss's lemma
    nor Eisenstein's lemma.
- `measurement/` — the M4 (proof-term size) measurement files and the
  measurement records.
  - `TermSizeCheck.lean` — measures Mathlib's
    `legendreSym.quadratic_reciprocity` and a copy of `qr_eisenstein`.
  - `measure_terms_zolotarev.lean` — `ZolotarevQR.lean` with the node
    counter appended; measures `zolotarev` and `qr_zolotarev`.
  - `measure_terms_jacobi.lean` — `JacobiViaEisenstein.lean` with the
    node counter appended; measures `jacobiSymE.quadratic_reciprocity`
    and `legendreSym_at_twoE`.
  - `measure_terms_veklych.lean` — `Veklych.lean` with the node
    counter appended; measures `qr_veklych`.
  - `measurements-draft.md`, `measurements-f.md`,
    `measurements-veklych.md` — the measurement records the paper's
    numbers were taken from.
- `logs/` — verification and measurement logs from the original runs
  (`verify.log`, `zolotarev-verify.log`, `zolotarev-qr-verify.log`,
  `jacobi-verify.log`, `termsize.log`, `cache-get.log`).
- `worklogs/` — working logs with iteration counts, the Zolotarev API
  survey, and the Veklych component-wise estimate.

## How to re-verify

1. Create a Lake project depending on Mathlib v4.35.0, pin the Lean
   toolchain to 4.35.0, and fetch the precompiled modules:
   `lake exe cache get`.
2. For each file `F` in `lean/`, run `lake env lean F` from the project
   directory. Expected: exit code 0, and the `#print axioms` lines at
   the end of each file report only `propext`, `Classical.choice`,
   `Quot.sound`.
3. Confirm the absence of incomplete proofs:
   `grep -n "sorry\|admit" lean/*.lean` returns nothing.

## How to re-measure

- M1 / file sizes: `wc -l -m lean/*.lean`.
- M4 (proof-term `Expr` node counts, without sharing, constants not
  unfolded): run each file in `measurement/` with `lake env lean`.
  Expected output:
  - `legendreSym.quadratic_reciprocity`: 65,135
  - `qr_eisenstein_copy`: 10,495
  - `zolotarev`: 135,225
  - `qr_zolotarev`: 20,847
  - `jacobiSymE.quadratic_reciprocity`: 1,359
  - `legendreSym_at_twoE`: 88,607
  - `qr_veklych`: 123,825
- M3 (route-specific dependencies) is a sum over the route-specific
  files listed in `measurement/measurements-draft.md`; it is an
  approximation by construction (see the paper, Sections 3 and 8).
- The Veklych route is measured, not estimated: `Veklych.lean` is
  1,036 lines and `qr_veklych` is 123,825 nodes; see
  `measurement/measurements-veklych.md`. The earlier component-wise
  estimate (470–780 lines) is kept in `worklogs/veklych-estimate.md`.
