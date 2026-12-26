# Verification logs

| Folder | Run by | Date (JST) | Environment |
|---|---|---|---|
| `original/` | Claude Opus 5.6, which also wrote the development | 2026-12-26, 08:40–08:47 | Linux x86-64 |
| `independent-reproduction/` | GPT-6.2 Sol Medium in Codex | 2026-12-26, 09:21–09:47 | Debian GNU/Linux 13, Linux x86-64 |

Both runs started from an empty directory and used the official precompiled files of Mathlib.

## Results of the independent reproduction

| Check | Result |
|---|---|
| Hashes of the source files, before and after | 23 of 23 agree |
| Commits of the 9 dependencies | all agree with `lake-manifest.json` |
| `lake build` | exit code 0, 8 of 8 modules, 6 min 51 s |
| Types and axioms of the three final theorems | as stated in the README |
| `leanchecker` | 8 of 8 modules, exit code 0 |
| Theorems that refute false variants | 12 of 12 |
| `nanoda` | exit code 0, 24,408 declarations, 0 type errors, 1 pretty-printer error |
| Warnings in the build log | 446 lines |

The SHA-256 of the exported declarations is the same in both runs:
`07f4c71f8711a0cd51f541083d5da8da20907f0793efa0b9c28f04c0f5200223`

The first access to git in the independent run failed because of a missing certificate authority (exit code 128). The certificates of the environment were then given explicitly. Verification of certificates was not switched off.

The run confirms that the proof can be rebuilt. It is not an assessment of the meaning of the statement, of novelty, or of physical interpretation.

## Changes made for publication

In the two logs of the independent reproduction, the path of the working directory was replaced by `<WORKDIR>` (5 lines). Nothing else was changed. The logs in `original/` are unchanged.
