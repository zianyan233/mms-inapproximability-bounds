import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-! Arithmetic certificates for the two additive MMS constructions.
The combinatorial rigidity argument is given in the paper. -/

namespace MmsInapproximability

open Filter
open scoped Topology

theorem depth_inequality (l : ℕ) (hl : 9 ≤ l) :
    12 * (48 * (l + 1) + 1) ≤ 13 * 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ]
    omega

noncomputable def epsilon (l : ℕ) : ℝ := 12 / 2 ^ l

noncomputable def goodsGap (l : ℕ) : ℝ := (1 - epsilon l) / (48 * l + 33 - epsilon l)
noncomputable def choresGap (l : ℕ) : ℝ := (1 - epsilon l) / (48 * l + 35 + epsilon l)

noncomputable def oldGoodsGap (l : ℕ) : ℝ := 1 / (96 * l + 65)
noncomputable def oldChoresGap (l : ℕ) : ℝ := 1 / (96 * l + 71)

private theorem epsilon_budget (l : ℕ) (hl : 9 ≤ l) :
    epsilon l * (48 * ((l : ℝ) + 1) + 1) ≤ 13 := by
  have h : (12 : ℝ) * (48 * ((l : ℝ) + 1) + 1) ≤ 13 * 2 ^ l := by
    exact_mod_cast depth_inequality l hl
  unfold epsilon
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact h

/-- The chore denominator controls both signs. D can be any upper bound on l+1,
in particular the binary logarithm of the number of agents used in the paper. -/
theorem level_bounds (l : ℕ) (hl : 9 ≤ l) (D : ℝ) (hD : (l : ℝ) + 1 ≤ D) :
    1 / (48 * D) ≤ choresGap l ∧ choresGap l ≤ goodsGap l := by
  have budget := epsilon_budget l hl
  have he : 0 < epsilon l := by unfold epsilon; positivity
  have hn : (0 : ℝ) ≤ l := by positivity
  have he' : epsilon l < 1 := by nlinarith [mul_nonneg hn he.le]
  have hg : 0 < 48 * (l : ℝ) + 33 - epsilon l := by linarith
  have hc : 0 < 48 * (l : ℝ) + 35 + epsilon l := by positivity
  constructor
  · refine le_trans (b := 1 / (48 * ((l : ℝ) + 1))) ?_ ?_
    · apply one_div_le_one_div_of_le (by positivity)
      linarith
    · unfold choresGap
      apply (div_le_div_iff₀ (by positivity) hc).2
      linarith
  · unfold choresGap goodsGap
    exact div_le_div_of_nonneg_left (by linarith) hg (by linarith)

/-- Apply the depth estimate using the integer size bound for the base family. -/
theorem binary_log_bounds (l n : ℕ) (hl : 9 ≤ l) (hn : 2 ^ (l + 1) ≤ n) :
    1 / (48 * Real.logb 2 n) ≤ goodsGap l ∧
    1 / (48 * Real.logb 2 n) ≤ choresGap l := by
  have power_le : (2 : ℝ) ^ (l + 1) ≤ n := by exact_mod_cast hn
  have log_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : 0 < (2 : ℝ) ^ (l + 1)) power_le
  have depth_le : (l : ℝ) + 1 ≤ Real.logb 2 n := by
    simpa [Real.logb_pow, Real.logb_self_eq_one] using log_le
  obtain ⟨hc, hg⟩ := level_bounds l hl (Real.logb 2 n) depth_le
  exact ⟨hc.trans hg, hc⟩

/-- Strict depth-by-depth improvement over the two original certificates. -/
theorem improves_old_gaps (l : ℕ) (hl : 9 ≤ l) :
    oldGoodsGap l < goodsGap l ∧ oldChoresGap l < choresGap l := by
  have h := level_bounds l hl ((l : ℝ) + 1) le_rfl
  constructor
  · refine lt_of_lt_of_le ?_ (h.1.trans h.2)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])
  · refine lt_of_lt_of_le ?_ h.1
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) l])

private theorem gap_ratio_limit (a b sign : ℝ) :
    Tendsto (fun l : ℕ =>
      ((1 - epsilon l) / (48 * (l : ℝ) + b + sign * epsilon l)) /
        (1 / (96 * (l : ℝ) + a))) atTop (𝓝 2) := by
  have he : Tendsto epsilon atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have numerator := (tendsto_const_nhds (x := (1 : ℝ)) |>.sub he).mul
    ((tendsto_const_nhds (x := (96 : ℝ))).add ((tendsto_const_nhds (x := a)).mul hi))
  have denominator := (tendsto_const_nhds (x := (48 : ℝ))).add
    (((tendsto_const_nhds (x := b)).add ((tendsto_const_nhds (x := sign)).mul he)).mul hi)
  have normalized := numerator.div denominator (by norm_num)
  norm_num at normalized
  apply normalized.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have h : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  dsimp
  rw [div_div_eq_mul_div, div_one]
  field_simp
  ring

theorem asymptotic_factors :
    Tendsto (fun l => goodsGap l / oldGoodsGap l) atTop (𝓝 2) ∧
    Tendsto (fun l => choresGap l / oldChoresGap l) atTop (𝓝 2) := by
  constructor
  · simpa [goodsGap, oldGoodsGap, sub_eq_add_neg] using gap_ratio_limit 65 33 (-1)
  · simpa [choresGap, oldChoresGap] using gap_ratio_limit 71 35 1

theorem five_agent_comparisons :
    (67 / 68 : ℚ) < 229 / 230 ∧
    ((1 / 68) / (1 / 230) : ℚ) = 115 / 34 ∧ (74 / 73 : ℚ) > 1 := by
  norm_num

#print axioms depth_inequality
#print axioms level_bounds
#print axioms binary_log_bounds
#print axioms improves_old_gaps
#print axioms asymptotic_factors
#print axioms five_agent_comparisons

end MmsInapproximability
