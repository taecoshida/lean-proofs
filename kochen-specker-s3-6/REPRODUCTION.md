# Reproduction

## Requirements

- Linux on x86-64. Both verification runs were made there; other systems were not tested.
- git, python3, about 10 GB of free disk space
- Access to GitHub and to the Mathlib cache

| Component | Version |
|---|---|
| Lean | 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36 |
| Mathlib | v4.37.1, commit 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf |

All dependencies are fixed in `lake-manifest.json`.

## Steps

1. Install Lean 4.37.1 ([release page](https://github.com/leanprover/lean4/releases/tag/v4.37.1)) and add its `bin` directory to `PATH`.
2. Optional: check the files with `sha256sum -c SHA256SUMS.txt`.
3. Build:

```
lake exe cache get
lake build
```

4. Full verification:

```
bash verify.sh
```

The last line should be `ALL CHECKS PASSED`. The script writes `BUILD_LOG.txt` and `CHECKER_LOG.txt` to the main directory.

## What verify.sh does

1. It downloads the Mathlib cache and builds the eight modules.
2. It searches the code, without comments, for `sorry`, `axiom`, `native_decide` and similar words.
3. It lists the axioms used by the theorems.
4. It runs `leanchecker` on each module. This replays the declarations of the module through the Lean kernel. Mathlib itself is not replayed.
5. It exports 25 theorems with everything they depend on, and checks the export with `nanoda`, an independent kernel.

`leanchecker`, `leanexport` and `nanoda_bin` are part of the Lean 4.37.1 distribution.

## Expected messages

- Many warnings, mostly a repeated notice about the import of Mathlib.
- From `nanoda`: `1 pretty printer errors: ["Unable to print axioms"]`. The type check itself reports no errors.
