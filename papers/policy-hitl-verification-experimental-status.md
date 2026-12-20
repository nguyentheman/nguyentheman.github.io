---
layout: default
title: "Experimental status: OpenTitan UART deterministic first layer"
permalink: /papers/policy-hitl-verification/experimental-status/
---

# Experimental status: deterministic first-layer OpenTitan UART review

**Author:** nguyentheman · **Report date:** 2026-12-20

> **Status:** The deterministic, source-traceable planning-layer experiments are complete. Full UART verification remains in progress. This report does not establish UART functional correctness: no RTL/UVM simulation was run.

## Scope and method

This experiment evaluates a deterministic requirements/vPlan review layer using curated structured inputs derived from the pinned OpenTitan UART specification, register description, testplan, RTL, and DV sources [1]. It checks approved coverage links, missing-coverage reporting, orphan-reference detection, and file-level input freshness. It does not implement the UART or test UART behavior.

The expanded baseline contains 24 requirements, 81 design entities, and 20 named testpoints. Sixteen testpoint-to-requirement mappings were source-reviewed and approved. Mapping approval means traceability was reviewed; it does not mean a test was simulated or passed. The toolchain was Python 3.10.12, deterministic engine 0.1.0, and HJSON 3.1.0.

## Results

| Experiment | Observed result |
|---|---|
| Parity smoke baseline | 1 requirement covered; no uncovered requirements or orphans. This small smoke case is not representative of the expanded dataset. |
| Expanded reviewed baseline | 21 of 24 requirements linked to an approved mapping; 3 remained uncovered (maximum baud rate, TX-done interrupt, and TX-empty interrupt). Four testpoints remained unmapped. No invalid requirement references or unresolved design-entity references were reported. |
| Missing-coverage perturbation | Removing 4 of 16 approved mappings (25%) made 6 additional requirements uncovered; all 6 were reported. The run reported 9 uncovered requirements total, including the 3 baseline gaps. |
| Orphan-reference perturbation | Five synthetic testpoints referenced absent requirement IDs; all 5 invalid references were detected. The run reported 9 orphan items total, including 4 pre-existing unmapped testpoints. |
| Freshness probes | Three controlled tracked-file edits were detected (3/3): a specification edit, a vPlan strategy edit, and a comment added to a copied RTL file. A separate unrelated README comment also marked the audit stale, a false invalidation caused by whole-file hashing. |

These are outcomes for the constructed inputs only, not estimates of general system accuracy. The freshness experiment checks file-level hash invalidation, not whether a change is semantically relevant. The RTL probe changed only a comment; it did not test RTL behavior.

## Validation and limitations

The deterministic engine's 11 Python unit tests pass; they were rerun while preparing this report. No LLM Planner/Critic, semantic weak-oracle or contradiction analysis, PDF/XLSX parsing, RTL/UVM simulation, functional coverage, or mutation testing has been performed. The Verilator lint flow reaches the pinned UART RTL but exits nonzero because three upstream width-expansion warnings are fatal under the current lint policy; no upstream RTL or warning policy was changed.

The project code, input dataset, generated outputs, and audit hashes remain in the private companion repository. Readers without repository access cannot independently reproduce the reported metrics from this page alone. The detailed records below require access to that repository:

- [Consolidated experiment status](https://github.com/nguyentheman/nguyentheman_icd/blob/main/research/policy-hitl-verification/experiments/results/uart-experiment-status-2026-12-20.md)
- [Expanded mapping review](https://github.com/nguyentheman/nguyentheman_icd/blob/main/research/policy-hitl-verification/experiments/results/uart-expanded-mapping-review.md)
- [Perturbation results](https://github.com/nguyentheman/nguyentheman_icd/blob/main/research/policy-hitl-verification/experiments/results/uart-expanded-perturbation-results.md)
- [Freshness experiment and probe records](https://github.com/nguyentheman/nguyentheman_icd/blob/main/research/policy-hitl-verification/experiments/results/uart-expanded-freshness-2026-12-20/README.md)

## Reference

[1] lowRISC, “OpenTitan UART hardware IP source,” revision `e20344f3c08ddb367f531efc42620d97da4e8117`, selected source tree `hw/ip/uart/`, Apache License 2.0. [Pinned UART source tree](https://github.com/lowRISC/opentitan/tree/e20344f3c08ddb367f531efc42620d97da4e8117/hw/ip/uart); [license](https://github.com/lowRISC/opentitan/blob/e20344f3c08ddb367f531efc42620d97da4e8117/LICENSE).
