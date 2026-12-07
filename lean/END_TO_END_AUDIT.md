# End-to-end Lean audit

The two main results are `MMS.large_ratios` and `MMS.five_ratios`. Both start from real, additive item values and quantify over all complete allocations. The construction and its structural proofs are in the standalone [Lean file](EndToEnd.lean). The [verification log](end_to_end_verification.log) records the compiler command, its output and its exit status.

## Domain and endpoints

| Mathematical object | Lean definition | Interpretation |
| --- | --- | --- |
| Agents, items and additive profiles | `MMS.Valuation n m` | A function from `Fin n` and `Fin m` to `ℝ`. Each constructed profile has a nonnegativity theorem. |
| Ordered partition into $k$ bundles | `MMS.Allocation k m`, `MMS.bundle` | Every item has exactly one image in `Fin k`. A fibre can be empty. `MMS.sum_bundles` proves conservation of any additive quantity. |
| Bundle value or positive chore cost | `MMS.bundleValue` | Sum of the agent's individual item values over the fibre. |
| Individual shares | `MMS.goodsMMS`, `MMS.choresMMS` | Supremum of partition minima, or infimum of partition maxima. For the positive agent counts in the paper all indexing types are finite and nonempty, so these are maxima and minima. |
| Simultaneous guarantees | `MMS.isGoodsAlphaMMS`, `MMS.isChoresAlphaMMS` | Weak inequalities for every recipient, measured against that recipient's own share. |
| Optimal simultaneous ratios | `MMS.goodsRatio`, `MMS.choresRatio` | The nested extrema of the recipient-specific ratios in section 1. `MMS.equipartition_mms` connects an equal-valued witness and the average bound to the exact individual benchmark. |

For five agents, equality is attainable. `MMS.Five.goods_exact` says that a feasible allocation exists **if and only if** the proposed ratio is at most $67/68$. `MMS.Five.chores_exact` gives the corresponding interval starting at $74/73$. The excluded integer thresholds are goods value 135 and chore cost 517. For the large family, $n>2^{\ell+1}$ makes the final logarithmic comparison strict. The Lean results therefore also exclude allocations satisfying the weak guarantee at the displayed logarithmic endpoint.

## Numbered results in the manuscript

| Manuscript result | Lean symbols | What the proof establishes |
| --- | --- | --- |
| Theorem 1, `thm:large` | `MMS.Large.large_goods`, `MMS.Large.large_chores`, `MMS.large_ratios` | For every natural $n\ge1026$, the two explicit $n$-agent, $4n$-item profiles have the stated obstructions with denominator $48\log_2 n$. The only external hypothesis is the lower bound on $n$. |
| Theorem 2, `thm:five` | `MMS.Five.goods_share`, `chores_share`, `goods_obstruction`, `chores_obstruction`, `achieves_goods`, `achieves_chores`, `MMS.five_ratios` | All five individual shares equal 136 or 511. Every complete allocation has a goods recipient at value at most 134 or a chore recipient at cost at least 518 in the respective instance. The two explicit witnesses attain these optima. |
| Lemma 3, `lem:rigid` | `MMS.Large.partition_equalBase`, `rigidity`, `base_partitions`, `distinct_partitions` | Both canonical partitions have uniform base weight. Every such partition has the same item-class multiplicities as one of them after a permutation of bundles and removal of padding. The top filler's family distinguishes the two possibilities. |
| Lemma 4, `lem:deficit` | `MMS.Large.canonical_deficit`, `owner_bound`, `deficit_bounds`, `profiles_nonnegative`, `shares` | Each item deficit lies between zero and $T$. The canonical owner deficit is $T$ in every bundle. The exact MMS values are $2W-T$ and $2W+T$. |
| Lemma 5, `lem:three` | `MMS.Large.threshold`, `bad_count`, `canonical_count` | In either owner partition the cardinality of the set of actual bundles whose other-type deficit reaches $T+g$ is exactly $2b+2$. |
| Proposition 6, `prop:ceiling` | `MMS.Large.forced_by_count`, `CountingCertificate`, `counting_ceiling`, `ceiling_envelope`, `ceiling_limsup`, `paperCertificate`, `attains_ceiling` | On the no-dummy subsequence, arbitrary nonnegative item deficits with the stated uniform totals and counting obstruction satisfy $Q/g\ge2+4/(n-2)$. The scaled gap has limit superior at most $1/48$ for either sign along every sequence of sizes tending to infinity. The paper's own deficits attain the limit. |

## Construction and certificate details

**Large inventory.** `MMS.Large.b`, `depth`, `delta` and `W` implement the manuscript parameters. Depth is computed as `(b - 1).log2 + 1`. The binary tree `familyTree` expands the first $s$ nodes of the penultimate level. `continuing_count`, `level_inventory` and `next_width` give the $r_k$, $h_k$ and $h_{k+1}=2r_k$ formulas. `branchRows` gives one bottom filler per leaf and three intermediate fillers per branching node. `rows` adds the top filler and the dummies. Each `cells` row has four individually allocable slots. `rows_length`, `address` and `tag` put these on `Fin (4*n)`. `typeOf` and `type_count` give the two populations. `weight`, `x`, `deficit`, `goods` and `chores` give the actual item profiles.

**Canonical partitions.** The item labels are fixed by the type-zero layout. For type one, `rows_exchange` proves that the inventory has identical multiplicities in the two layouts. `matching` constructs a permutation by matching equal-label fibres. `partition` uses this permutation, and `partition_sum` proves its bundle values against arbitrary additive tests. Choice only affects the identities of interchangeable copies. The type-one witness partitions the same items as the type-zero witness.

**Arbitrary allocations.** `bag_sum` and `conservation` transfer additive tests from raw fibres. The residue argument and the inventory totals force one filler and three main items in every ordinary bundle. The proof of `shaped` uses the sum of squared main-item levels. For a fixed level sum, each integral displacement $z$ satisfies $z(z-1)\ge0$. The canonical bundles attain the resulting lower bound on squares, so every equal-weight bundle attains it. This gives levels $k,k,k$ or $k,k+1,k+1$. `rigidity` then exhausts the incoming family's stock at each level. `local_key` recovers the actual $A,S,L'$ patterns from their offsets. `lift_key` counts the intermediate bundles with a large anchor and `base_partitions` matches whole bundles. Its integer class tests include the indicator of each physical item class. The tests give equal weight to the three construction indices of an intermediate filler at the same level and zero weight to padding.

**Exclusion and normalization.** `integer_imbalance` handles unequal integer base weights. `conflicting_recipient` handles equal base weights by comparing the threshold count to the size of the owner population. `obstruction` proves the absolute loss $g$ for both signs. `normalized_gap` uses the depth inequality and `Real.logb 2` to normalize that loss. The scalar results from the existing arithmetic file are reproduced in the namespace `MMS.Scalar`. They include `depth_inequality`, `level_bounds`, `binary_log_bounds`, `improves_old_gaps` and `asymptotic_factors`. `MMS.Large.first_inventory` checks the paper's exact example at $n=1026$.

**Eighteen items.** In `MMS.Five`, the items are labeled in the manuscript's class order. `letter`, `stock`, `goodsR`, `goodsC`, `choresR` and `choresC` give the multiplicities and all four integer tables. `valuation` embeds those scores into the same real domain as the large instances. `ownerPartition` explicitly assigns the 18 individual copies for each of the two share witnesses. `goodsWitness`, `choresWitness` and `attained_scores` check the displayed allocations and their five recipient scores.

**Finite exclusion test.** The sum of the received goods values is at most 691. The sum of the received positive chore costs is at least 2496. Consequently a successful allocation at the first excluded threshold must put every bundle score in $[135,151]$ or every cost in $[428,517]$. `pairs_complete` and `codes_complete` cover the class counts of every raw bundle. `candidate_counts` checks the 8192-vector inventory and the four candidate-list lengths in Table 2. For the no-match test, `goodsCode` and `choresCode` project the count vector onto a single integer. Complete allocations preserve its sum. `advance_sound` and `mask_sound` show that every feasible allocation sets the full-inventory bit after two row and three column additions. Kernel reduction proves that the bit is clear in each instance. A collision could only add a candidate to the test. The proof requires no assumption about injectivity and no enumeration of the $5^{18}$ item assignments.

**Earlier five-agent benchmark.** `MMS.Five.legacy_shares` and `legacy_losses` check the older profiles and their reversed perturbations using the same raw allocations and integer test. `shortfall_factors` checks both numerical comparison factors. `MMS.Scalar.five_agent_comparisons` checks the rational comparison with $229/230$.

## Scope of verification

The original hexadecimal pair-sumset cardinalities $3708,3723,4301,4312$ are intermediate diagnostics of the manuscript's meet-in-the-middle computation. The Lean exclusion proof uses the projected sumset described above. The independent run of `python3 -B scripts/verify.py` reproduced all four diagnostic cardinalities. They are outside the Lean claims. The finite Python sample of 176 large inventories, exploratory searches around three- and four-agent instances, bibliographic priority claims and open questions are also outside the Lean statements. The quantified large-family theorems have no sampling or upper cutoff in $n$.

## Kernel dependencies

The final compile exited with status 0 under Lean 4.33.1 with warnings treated as errors. All 148 theorem declarations, including private proof lemmas, have a matching dependency report.

| Exact axiom set | Number of theorems |
| --- | ---: |
| `[propext, Classical.choice, Quot.sound]` | 129 |
| `[propext, Quot.sound]` | 12 |
| `[propext]` | 7 |

<details>
<summary>Exact compiler output for every theorem</summary>

```text
'MMS.sum_bundles' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.equipartition_mms' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.score_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.witness_shares' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.goods_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.chores_share' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.achieves_goods' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.achieves_chores' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.counts_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.score_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.pairs_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.codes_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.advance_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.mask_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.goods_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Five.chores_test' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.score_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.bound_each' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.bound_each_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.goods_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.chores_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.goods_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.chores_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.candidate_counts' depends on axioms: [propext]
'MMS.Five.attained_scores' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.legacy_shares' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.legacy_losses' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Five.shortfall_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.tree_leaves' depends on axioms: [propext, Quot.sound]
'MMS.Large.branch_length' depends on axioms: [propext, Quot.sound]
'MMS.Large.size_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.rows_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.legal_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.legal_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.rem_flip' depends on axioms: [propext]
'_private.lean.EndToEnd.0.MMS.Large.branch_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.rows_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.rowAt_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.sum_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.sum_tag' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.matching' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.partition_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.fold_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.fold_bottom' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.fold_mid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.fold_dummy' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.canonical_weight' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.main_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.deficit_filler' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.canonical_deficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.shares' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.eps_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.alt_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.alt_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.pert_bottom' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.owner_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.cell_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.tag_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.deficit_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.deficit_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.weight_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.profiles_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.eval_collect' depends on axioms: [propext]
'MMS.Large.bag_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.conservation' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.fold_filler' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.canonical_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.Bag.eval_filler' depends on axioms: [propext, Quot.sound]
'MMS.Large.Bag.eval_mass' depends on axioms: [propext, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.filler_mod' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.mass_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.collect_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.bag_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.filler_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.tight_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.one_filler_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.canonical_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.int_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.level_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.offsets' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.local_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.shaped' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.fits_eval' depends on axioms: [propext, Quot.sound]
'MMS.Large.probe_main' depends on axioms: [propext]
'MMS.Large.measure_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.row_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.no_top' depends on axioms: [propext]
'MMS.Large.unique_top' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.hit_measure' depends on axioms: [propext, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.role_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.incoming' depends on axioms: [propext, Quot.sound]
'MMS.Large.rigidity' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.pull_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.sorted_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.eval_three' depends on axioms: [propext, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.three_letters' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.sorted_offsets' depends on axioms: [propext, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.payload_row' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.local_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.lift_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.canonical_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.base_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.parity_cases' depends on axioms: [propext]
'MMS.Large.parity_next' depends on axioms: [propext]
'MMS.Large.bad_bit' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.alt_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.branch_bad' depends on axioms: [propext, Quot.sound]
'MMS.Large.bad_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.population' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.conflicting_recipient' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Large.shape_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.deficit_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.assigned' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.integer_imbalance' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Scalar.depth_inequality' depends on axioms: [propext, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Scalar.epsilon_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Scalar.level_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Scalar.binary_log_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Scalar.improves_old_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.lean.EndToEnd.0.MMS.Scalar.gap_ratio_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Scalar.asymptotic_factors' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Scalar.five_agent_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.share_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.normalized_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.large_goods' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.large_chores' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.ratio_le_of_goods_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.le_ratio_of_chores_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.large_ratios' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.five_ratios' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.counting_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.envelope_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.depth_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.ceiling_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.ceiling_limsup' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.next_width' depends on axioms: [propext, Quot.sound]
'MMS.Large.continuing_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.level_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.partition_equalBase' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.canonical_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.distinct_partitions' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.type_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.forced_by_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.attains_ceiling' depends on axioms: [propext, Classical.choice, Quot.sound]
'MMS.Large.first_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
```

</details>
