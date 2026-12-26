# Use of AI and provenance

## Roles

| Who | Role |
|---|---|
| Claude Opus 5.6 (Anthropic) | Selected the problem within the research programme of the author; found both proofs; wrote the Lean development, including the formal statement; drafted the paper |
| Gemini Helium | Audits: a blind attempt to refute the theorem, audits of the original proof, of the formal statement and of the paper draft, and an assessment before publication |
| GPT-6.2 Sol Medium, in Codex | Repeated the Lean verification in a separate environment |
| Tae Coshida (author) | Set the research theme and its direction; directed and managed the individual steps; reviewed the reported results of the audits and of the repeated verification |

The author did not write the mathematical proofs and has not checked them independently. The author has not independently compared the formal statement with the theorem in the paper.

**No human expert has reviewed this work.** The audits were made by AI systems and are not peer review.

## Audits and checks

| Step | By | Result |
|---|---|---|
| Blind audit and proof comparison | Gemini Helium | The theorem was confirmed. A separate claim about ℤ[1/√2], made together with the first proof, was refuted. It is not part of the paper |
| Audit of the original proof | Gemini Helium | Pass |
| Audit of the formal statement | Gemini Helium | Conditional pass: the formal statement and the theorem agree. Open at that time: a rebuild by the auditor, the remark on the axiom of choice, access to the full text of the cited papers |
| Audit of the paper draft | Gemini Helium | Conditional pass: no substantive mathematical flaw reported. Open: comparison of some citations with the full text of the cited papers |
| Repeated verification in a separate environment | GPT-6.2 Sol Medium, in Codex | Reproduced |
| Assessment before publication | Gemini Helium | Suitable for release after minor revision |

## What supports the result

- The proofs, the Lean code and the paper come from the same model. Their agreement with each other is not independent evidence.
- The Lean kernel and the separately written checker `nanoda` accepted the formal proof. This check does not depend on any AI system.
- These tools do not decide whether the formal statement means what the paper says. That was examined by an AI audit only.
- The parts of the paper that are not formalized were examined by AI audits only.

## A known gap in the records

One of the earlier audits (of the original proof) was distributed with a list of SHA-256 values. Three of its five files, as received, do not match that list. The cause is not known. Its report also called itself a human review; this is wrong, it was an AI audit. Neither the proof nor the paper relies on that record.
