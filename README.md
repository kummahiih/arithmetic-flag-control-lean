# Arithmetic Control of Canonical Filtrations in Lattice Agreement Domains

Lean 4 proofs and exact finite checks for Pauli Rikula's fourth revision.

[Revision 4 manuscript](https://github.com/kummahiih/python-lattice-filtration-equations/blob/revision/arithmetic-control-v4/paper/arithmetic-control-v4/arithmetic-flag-control-v4.pdf) · [LaTeX and claim mappings](https://github.com/kummahiih/python-lattice-filtration-equations/tree/revision/arithmetic-control-v4/paper/arithmetic-control-v4) · [Published v3](https://certxiv.org/abs/certxiv:2612.00067v3) · [Claim statements](lean/AClaims.lean)

Given a rational flag, find the least index at which it becomes the canonical slope filtration, and count the distinct subgroups that work. For the complete coordinate flag of the cubic lattice in dimension four the answer is index **24** with **12** minimizers.

## Replay

From the repository root with Lean 4.34.0 and Python 3.10 or later, run

```sh
sh replay.sh
```

The [script](replay.sh) builds all modules, replays each in the Lean kernel, prints the axiom dependencies of the [audited results](checks/Audit.lean) and runs the three checks listed in [certxiv.json](certxiv.json). Set `PYTHON=python3` if needed. The project uses Lean's own libraries and Python's standard library. The Python scripts run independently of Lean.

## Reading the proofs

[The public declarations](lean/AClaims.lean) use the namespace `ArithmeticFlagControlResults`. The table lists their suffixes. Each statement shows the hypotheses required to use it.

| Paper | Declarations | Proofs |
| --- | --- | --- |
| §3 | `hermite_classification`, `tuple_multiplicity`, `fixed_index_count` | [Subgroups](lean/ChartSubgroups.lean), [block counts](lean/FlagRealizations.lean) |
| §4 | `uniform_margin`, `perturbation_margin`, `scaled_search` | [Inequalities](lean/RootStabilityMargin.lean), [scale](lean/ScaledThreshold.lean), [finite scan](lean/BoundedFlagSearch.lean) |
| §5 | `greedy_arithmetic`, `cubic_four` | [Least tuple](lean/FlagRealizations.lean), [example](lean/FlagExamples.lean) |
| §6 | `finite_stability_test` | [Supplied exterior data and bounds](lean/ExteriorStage.lean) |
| §7 | `split_lift`, `ambient_count`, `ambient_minimum` | [Intersection and lifts](lean/AgreementLiftCount.lean), [minimum](lean/FlagRealizations.lean) |
| §9 | `flat_roots`, `implied_arrows` | [Port and arrow operations](lean/CategoryEquation.lean), [paths](lean/FiltrationWords.lean) |
| §9 | `word_scan`, `block_encoding` | [Two executable passes](lean/CutScan.lean), [inverse construction](lean/BlockEncoder.lean) |
| §9 | `choice_digits`, `subgroup_roots` | [Disjoint paths and a reader for an enumerated family](lean/ChoiceRoots.lean) |

[RootRowSum.minor_bound](lean/RootRowSum.lean) derives the lower bound on the sum of squares from a pivot, oriented minors and an alternating row-additive form on rows summing to zero. The paper supplies the determinant interpretation, Cauchy–Binet, the Euclidean perturbation argument and the geometric stability criterion. The arithmetic solver requires a stage test and a seed whose positive dilates pass. The formalized results do not establish correctness of the Python programs.

## Two equations, two questions

The word `abcad` has cuts at positions 0, 4 and 5. The corresponding sets of basis labels have sizes 0, 3 and 4. A separate equation on paths of choice labels records which subgroup realizes a flag. For the cubic flag, prefix lengths with 2, 2 and 3 possibilities record three free Hermite entries. Section 9 proves the shortest-word bound and explains how to recover the matrices from these digits.

- [Metric and count checks](verify_arithmetic_flag_control.py) compare primal, dual and exterior tests and check lift families.
- [Coordinate checks](verify_flags.py) test all 201,677 cubic forms through index 24 and recover kernel intersections by congruences in two bases.
- [Root checks](verify_category_roots.py) compare literal state equality with cuts on 21,844 words and with reachability on 66,066 small graphs. They reconstruct the 12 cubic, 4 kernel and 16 ambient minimizers.

## Provenance

The [v3 TCB-0 report](https://certxiv.org/objects/verifications/job-fbc7471fc98e/BBIDU5NYWWVF32QIJLOCEXGHGD/report.json) applies to the [v3 source at b7c4ba89bc7e](https://github.com/kummahiih/python-lattice-filtration-equations/tree/b7c4ba89bc7e90e37776dccde0c77d6605c20f75). Revision 4 has a separate verification target here. Its manuscript pins one commit of this repository.

The 25 existing Lean modules were copied unchanged from that source, including `LatticeFiltration/FiltrationWords.lean` under its shorter module path. The six additions are AClaims, BlockEncoder, CategoryEquation, ChoiceRoots, CutScan and RootRowSum. The first two Python checks come from v3. The root checks are new. See the [MIT license](LICENSE) and [upstream notice](UPSTREAM-LICENSE).
