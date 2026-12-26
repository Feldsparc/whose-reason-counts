# Whose Reason Counts?

**Auditing Legal Attribution with Unreliable Reports**

[Read the working paper (PDF, 14 pages)](replication/manuscript/neutral.pdf) · [Check a claim](replication/claims.csv) · [Disclosure](replication/disclosure.md) · [Reuse terms](NOTICE.md)

A judge accepts a sentence negotiated by the parties. Can a legal information system attribute the parties’ explanation to the judge? A matching sentence gives no answer about incorporation. Even if both give the same explanation, they may have reached it independently.

This repository accompanies revision 2 of a formal working paper. It studies how many reports a curator needs when each report gives the weakest grade among a permitted set of checks. Each speaker’s checks must refer to the same candidate explanation. Three different passages can each support a different pair of checks without any passage supporting all three.

## What the numbers mean

Consider two speakers with three checks each. A report can examine any pair of checks within one speaker. Assume one wrong reply in the entire audit, no losses, and fresh reports on demand. The task is to recover **both speakers’ grades**.

| Strategy | Worst-case calls |
|---|---:|
| Best batch fixed in advance | 10 |
| Certify each selected panel separately, adapting to replies | 9 |
| Joint adaptive policy with memory | 7 |

The joint policy keeps past answers when replacing a current minimum. Over 115 small menus it improved on separate adaptive certification by one call in eight cases and tied in the other 107. These are exhaustive counts for those menus.

**Adoption is a different question.** If the link between speakers can vary independently and cannot be observed, no number of source reports decides adoption. For the binary example with acceptance given, a separate unrestricted link report gives optimal costs of 13 fixed or 9 adaptive calls. Table 3 in the paper shows how changing the rule changes the cost.

## Reproduce offline

Use CPython 3.9 or later with the standard library and Lean 4.35.0 on `PATH`. From the repository root run

~~~sh
python3 -IBS reproduce.py --check
python3 -IBS reproduce.py
~~~

The first command verifies the [manifest](manifest.json) using Python alone. The second verifies the same files, runs the scientific checks in a fresh temporary directory, then independently recomputes selected counts and costs. It needs no model, network, API key or third-party Python library. A successful run ends with `PASS. Offline replication and manuscript checks agree.`

| Evidence | What to inspect |
|---|---|
| [Original comparisons](replication/code/cases.csv) | 319 rows, 313 distinct inputs and 185 feasible rows |
| [Policy paths](replication/code/paths.csv) | 20,928 terminal paths and 61,238 world-specific prefixes in the audit |
| [Additional comparisons](replication/code/extensions.csv) | 2,035 rows including 635 binary and 1,275 ternary decision cases |
| [Proofs](replication/proof/) | 40 Lean results on selected obligations |
| [Independent checks](checks.py) | Recounts the menus and computes the triangle and link costs without the study solver |

Read CSV identifiers as strings to preserve leading zeros. In the `families` rows remove the reference answer vector (111 for binary, 20 for ternary) from the lexicographically ordered possible answers. Bit *i* of `instance` includes remaining vector *i* as a negative, counting from zero. Each family is checked at five fault budgets.

### Typeset the paper

The [editable source](replication/manuscript/neutral.tex) and vector figure are included. This optional step needs a local TeX installation. With Tectonic 0.17.0 and a populated cache, in a disposable copy run

~~~sh
cd replication/manuscript
SOURCE_DATE_EPOCH=1798243200 FORCE_SOURCE_DATE=1 TZ=UTC tectonic -C --untrusted neutral.tex
~~~

This overwrites the local PDF. Fonts and TeX resources can affect its bytes. The distributed PDF is the reference edition.

## Scope and credit

The results concern transmission of assigned grades. They do not measure expert reliability, decide a legal dispute or establish that a grading rule captures the intended concept. The examples are constructed. The paper supplies the general mathematical proofs, and the Lean files check selected steps.

This working draft has no claim of peer-reviewed acceptance. [Feldsparc](https://github.com/Feldsparc) maintains the replication project. The [citation file](CITATION.cff) credits the software distribution. The [disclosure](replication/disclosure.md) describes the roles of OpenAI Codex, Google Gemma 3, Alibaba Qwen3.5 and separate technical feedback. The release number identifies this distribution.
