---
layout: default
title: "OpenTitan UART: experiment plan and results"
permalink: /papers/policy-hitl-verification/experimental-status/
---

# OpenTitan UART: experiment plan and results

**Author:** nguyentheman · **Report date:** 2026-12-21

> **Status: ongoing research.** The records describe small, controlled review experiments and hand-written RTL smoke tests. They do not establish full UART correctness or completion of the research plan.

## The big picture

The project asks whether a system can check a verification plan against a hardware specification and help produce useful tests. The trial uses a pinned version of the public OpenTitan UART \[1\].

| Plan area | Current position | What it means |
|---|---|---|
| Requirements and test-plan links | Initial deterministic review reported | The tool can report missing links in a curated dataset. A link is not a passing test. |
| Deliberately broken plans | Two controlled cases reported | Selected missing links and fake references were detected; this is not a general accuracy score. |
| Change tracking | Partial | File changes were detected; a special rule avoided one false alarm. Semantic change tracking is not established. |
| RTL execution | Directed smoke tests reported | Small hand-written tests exercised RX and the UART top. They are not a full regression. |
| Remaining research | Not complete | Multimodal parsing, semantic critique, broader mutants, coverage, and upstream UVM remain open. |

**Bottom line:** The recorded tests provide limited early evidence. They do not yet prove the proposed end-to-end workflow or its trial targets.

## Steps against the plan

Each result below is taken from the project's saved experiment records. The submitted snapshot's full-top raw simulation output was not located during this review, and these historical runs were not independently repeated for this page.

### 1. Pin the inputs and review the baseline

**Goal:** Build a traceable requirements ledger, hardware facts, and test-plan links from stable UART inputs.

**What changed:** The project pinned OpenTitan revision `e20344f3c08ddb367f531efc42620d97da4e8117` \[1\] and created a structured review engine and curated dataset.

**What the records show:** The dataset contains 24 requirements, 81 design entities, and 20 testpoints. The recorded review links 21 requirements to approved mappings; three requirements remain uncovered and four testpoints unmapped. Approval means the mapping was reviewed, not that a test passed.

### 2. Check missing links and fake references

**Goal:** See whether the review identifies known problems in deliberately changed plans.

**What changed:** One case removed four of 16 approved testpoints; another added five fake requirement references.

**What the records show:** The first case reported all six newly uncovered requirements; the second reported all five planted invalid references. These results apply to those constructed cases only.

### 3. Check whether changes make results stale

**Goal:** Detect meaningful changes without needlessly invalidating results.

**What changed:** File hashing was added, followed by an optional rule that ignores HTML comments in one selected Markdown file.

**What the records show:** Changes to the specification, a test-plan strategy, and an RTL-file comment were detected. An unrelated HTML comment in the selected Markdown file stayed fresh under the optional rule. This is file-level tracking, not proof of semantic dependency analysis. PDF and spreadsheet changes were not tested.

### 4. Run an isolated receiver smoke test

**Goal:** Establish a small executable RTL test before integrated verification.

**What changed:** A hand-written testbench and a Verilator runner were added for the UART receiver.

**What the records show:** Four directed data, parity, and framing cases were reported as passing. This does not cover the integrated UART.

### 5. Try selected RTL mutations

**Goal:** Check whether the receiver smoke test detects some deliberately introduced faults.

**What changed:** Three copied RTL variants forced incorrect data, parity-error, or framing-error outputs.

**What the records show:** All three compiled and were detected by their intended checks. They were selected sensitivity checks, not the plan's representative 25–50-mutant campaign.

### 6. Find an integrated simulation path

**Goal:** Exercise more of the UART using free tools.

**What changed:** The project prepared the UART dependencies and added core-level and full-top Verilator harnesses.

**What the records show:** The default integrated lint run stopped on width-expansion warnings. Later smoke runners allowed warnings to remain nonfatal; this is not a passing lint result. The pinned upstream UVM configuration selects VCS \[1\]; that regression was not run.

### 7. Exercise the UART top

**Goal:** Check selected serial and register behaviors through the integrated UART.

**What changed:** A hand-written testbench added directed bus, RX, TX, FIFO, interrupt, loopback, and reset checks.

**What the records show:** The full-top smoke was reported as passing. It is a limited non-UVM test, not a coverage or performance result. Its reset loop is sequential, not seeded random traffic.

**Important review correction:** The testbench does not independently confirm the internal filter tap history before its majority comparison. Its start-pulse sweep does not establish an exact acceptance threshold or independently verify coverage of all phases. Those findings remain unverified, even though the recorded smoke run passed.

### 8. Reconcile results with the plan

**Goal:** Separate demonstrated checks from the full proposed research targets.

**What changed:** This page groups the work by goal, change, and recorded result, and corrects the unsupported interpretations noted above.

**What remains:** PDF/spreadsheet and figure extraction; Planner/Critic, weak-oracle and contradiction cases; broader mutation and coverage campaigns; randomized traffic; sustained drift and throughput tests; and a suitable open-source path for broader verification. None is claimed complete here.

## Tools, evidence, and limitations

The recorded environment used Verilator 5.048 \[2\], Python 3.10.12 \[3\], HJSON 3.1.0 \[4\], and FuseSoC 2.4.5 \[5\]. Verilator is available under LGPL-3.0 or Artistic-2.0; Python uses the PSF license; HJSON offers MIT terms; and FuseSoC uses BSD-2-Clause. OpenTitan is Apache-2.0 \[1\].

The [experimental plan](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/docs/papers/exprimental_plan.md), [submitted step report](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-experiment-plan-step-report-2026-12-21.md), and evidence below require access to the private companion repository:

- [Baseline review](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-expanded-mapping-review.md), [perturbation results](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-expanded-perturbation-results.md), and [freshness results](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-expanded-freshness-normalized-2026-12-20/README.md).
- [Receiver smoke](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-rx-smoke-2026-12-20.md), [mutation smoke](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-rx-mutation-smoke-2026-12-20.md), [integration feasibility](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-integrated-simulation-feasibility-2026-12-20.md), and [full-top smoke](https://github.com/nguyentheman/nguyentheman_icd/blob/06ba67463a9570bbe6502af88cbc01ecefa56a8e/research/policy-hitl-verification/experiments/results/uart-tlul-register-smoke-2026-12-20.md).

Some older records contain the unsupported interpretations corrected on this page. Readers without access cannot independently reproduce the project results from this page alone.

The [architecture paper](/papers/policy-hitl-verification/) describes the proposal; its earlier status notice predates the RTL smoke tests.

## References

\[1\] lowRISC, “OpenTitan UART hardware IP,” revision `e20344f3c08ddb367f531efc42620d97da4e8117`. \[Online\]. Available: <https://github.com/lowRISC/opentitan/tree/e20344f3c08ddb367f531efc42620d97da4e8117/hw/ip/uart>. [License](https://github.com/lowRISC/opentitan/blob/e20344f3c08ddb367f531efc42620d97da4e8117/LICENSE).

\[2\] Verilator contributors, “Verilator,” version 5.048. \[Online\]. Available: <https://github.com/verilator/verilator/tree/v5.048>. [Licensing](https://github.com/verilator/verilator/blob/v5.048/README.rst#open-license).

\[3\] Python Software Foundation, “Python,” version 3.10.12. \[Online\]. Available: <https://github.com/python/cpython/tree/v3.10.12>. [License](https://github.com/python/cpython/blob/v3.10.12/LICENSE).

\[4\] Hjson contributors, “hjson,” version 3.1.0, Python Package Index. \[Online\]. Available: <https://pypi.org/project/hjson/3.1.0/>. [License](https://github.com/hjson/hjson-py/blob/master/LICENSE.txt).

\[5\] FuseSoC contributors, “FuseSoC,” version 2.4.5. \[Online\]. Available: <https://github.com/olofk/fusesoc/tree/2.4.5>. [License](https://github.com/olofk/fusesoc/blob/2.4.5/LICENSE).
