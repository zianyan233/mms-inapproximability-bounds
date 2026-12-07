import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Maximin shares for indivisible goods and chores

The two constructions use real additive valuations on total item-to-agent maps.
The five-agent certificate uses kernel reduction over class counts. The large
construction builds the partially expanded binary tree and analyzes arbitrary
fibres of an allocation by conservation of item multiplicities.
-/

/-! Complete allocations are functions. Empty fibres are legal bundles. -/

namespace MMS

abbrev Valuation (n m : ℕ) := Fin n → Fin m → ℝ
abbrev Allocation (k m : ℕ) := Fin m → Fin k

def bundle {k m : ℕ} (A : Allocation k m) (j : Fin k) : Finset (Fin m) :=
  Finset.univ.filter fun e => A e = j

def bundleValue {n k m : ℕ} (v : Valuation n m) (i : Fin n)
    (A : Allocation k m) (j : Fin k) : ℝ := ∑ e ∈ bundle A j, v i e

noncomputable def goodsMMS {n m} (v : Valuation n m) (i : Fin n) : ℝ :=
  ⨆ A : Allocation n m, ⨅ j : Fin n, bundleValue v i A j

noncomputable def choresMMS {n m} (v : Valuation n m) (i : Fin n) : ℝ :=
  ⨅ A : Allocation n m, ⨆ j : Fin n, bundleValue v i A j

def isGoodsAlphaMMS {n m} (v : Valuation n m) (a : ℝ) (A : Allocation n m) : Prop :=
  ∀ i, a * goodsMMS v i ≤ bundleValue v i A i

def isChoresAlphaMMS {n m} (v : Valuation n m) (a : ℝ) (A : Allocation n m) : Prop :=
  ∀ i, bundleValue v i A i ≤ a * choresMMS v i

theorem sum_bundles {k m} {R : Type*} [AddCommMonoid R] (w : Fin m → R)
    (A : Allocation k m) : ∑ j, ∑ e ∈ bundle A j, w e = ∑ e, w e := by
  simp only [bundle, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp

theorem equipartition_mms {n m} (v : Valuation n m) (i : Fin n)
    (P : Allocation n m) (u : ℝ) (h : ∀ j, bundleValue v i P j = u) :
    goodsMMS v i = u ∧ choresMMS v i = u := by
  have : Nonempty (Fin n) := ⟨i⟩
  have total (A : Allocation n m) :
      ∑ j, bundleValue v i A j = ∑ _ : Fin n, u := by
    calc
      _ = ∑ e, v i e := sum_bundles _ _
      _ = ∑ j, bundleValue v i P j := (sum_bundles _ _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => h j
  constructor
  · apply le_antisymm
    · apply ciSup_le
      intro A
      by_contra! hlt
      have hh (j : Fin n) : u < bundleValue v i A j :=
        hlt.trans_le (ciInf_le (Finite.bddBelow_range _) j)
      exact (ne_of_gt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => hh j))) (total A)
    · unfold goodsMMS
      exact (le_ciInf (fun j => (h j).ge)).trans (le_ciSup (f := fun A : Allocation n m => ⨅ j, bundleValue v i A j) (Finite.bddAbove_range _) P)
  · apply le_antisymm
    · unfold choresMMS
      exact (ciInf_le (Finite.bddBelow_range _) P).trans (ciSup_le (fun j => (h j).le))
    · apply le_ciInf
      intro A
      by_contra! hlt
      have hh (j : Fin n) : bundleValue v i A j < u :=
        (le_ciSup (Finite.bddAbove_range _) j).trans_lt hlt
      exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => hh j))) (total A)


#print axioms sum_bundles
#print axioms equipartition_mms

end MMS

/-! ## The two five-agent instances and the integer exclusion certificate -/

namespace MMS.Five

abbrev Class := Fin 8
abbrev Agent := Fin 5
abbrev Item := Fin 18

def letter : Item → Class := ![0,0,0,1,2,2,2,3,3,3,4,4,4,5,6,6,6,7]
def stock : Class → ℕ := ![3,1,3,3,3,1,3,1]

def goodsR : Class → ℕ := ![24,64,42,92,2,18,18,64]
def goodsC : Class → ℕ := ![23,65,40,92,2,16,21,65]
def choresR : Class → ℕ := ![96,223,151,353,7,72,72,223]
def choresC : Class → ℕ := ![84,224,147,350,21,70,77,224]

def profile (r c : Class → ℕ) (i : Agent) := if i.val < 2 then r else c
def valuation (r c : Class → ℕ) : Valuation 5 18 := fun i e => profile r c i (letter e)
abbrev goods := valuation goodsR goodsC
abbrev chores := valuation choresR choresC

def ownerPartition (i : Agent) : Allocation 5 18 :=
  if i.val < 2 then ![0,0,0,0,1,2,3,1,2,3,1,2,3,4,4,4,4,4]
  else ![1,2,3,4,0,0,0,1,2,3,4,4,4,0,1,2,3,4]

def goodsWitness : Allocation 5 18 := ![3,3,3,3,0,2,4,0,2,4,2,3,4,1,1,1,1,1]
def choresWitness : Allocation 5 18 := ![3,3,3,3,0,2,4,0,2,4,3,3,4,1,1,1,1,1]

def score (f : Class → ℕ) (S : Finset Item) := ∑ e ∈ S, f (letter e)

theorem score_cast (r c : Class → ℕ) (i : Agent) (A : Allocation 5 18) (j : Agent) :
    bundleValue (valuation r c) i A j = (score (profile r c i) (bundle A j) : ℝ) := by
  simp [bundleValue, score, valuation]

private theorem witness_shares : ∀ i j : Agent,
    score (profile goodsR goodsC i) (bundle (ownerPartition i) j) = 136 ∧
    score (profile choresR choresC i) (bundle (ownerPartition i) j) = 511 := by decide

theorem goods_share (i : Agent) : goodsMMS goods i = 136 := by
  apply (equipartition_mms _ i (ownerPartition i) 136 ?_).1
  intro j
  rw [score_cast, (witness_shares i j).1]
  norm_num

theorem chores_share (i : Agent) : choresMMS chores i = 511 := by
  apply (equipartition_mms _ i (ownerPartition i) 511 ?_).2
  intro j
  rw [score_cast, (witness_shares i j).2]
  norm_num

theorem achieves_goods : isGoodsAlphaMMS goods (67 / 68) goodsWitness := by
  have h : ∀ i : Agent, 134 ≤ score (profile goodsR goodsC i) (bundle goodsWitness i) := by decide
  intro i
  rw [goods_share, score_cast]
  norm_num
  exact_mod_cast h i

theorem achieves_chores : isChoresAlphaMMS chores (74 / 73) choresWitness := by
  have h : ∀ i : Agent, score (profile choresR choresC i) (bundle choresWitness i) ≤ 518 := by decide
  intro i
  rw [chores_share, score_cast]
  norm_num
  exact_mod_cast h i

def counts (S : Finset Item) (k : Class) := (S.filter fun e => letter e = k).card

private theorem counts_le (S : Finset Item) (k : Class) : counts S k ≤ stock k := by
  have h : ∀ j, counts Finset.univ j = stock j := by decide
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))

private theorem score_eq (S : Finset Item) (f : Class → ℕ) :
    score f S = ∑ j, counts S j * f j := by
  rw [score, ← Finset.sum_fiberwise S letter]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ _e ∈ S.filter (fun e => letter e = j), f j := by
      apply Finset.sum_congr rfl
      intro e he
      rw [(Finset.mem_filter.mp he).2]
    _ = _ := by simp [counts]

/-- All (score, additive code) pairs for subinventories of a bounded stock. -/
def pairs : {d : ℕ} → (Fin d → ℕ) → (Fin d → ℕ) → (Fin d → ℕ) → List (ℕ × ℕ)
  | 0, _, _, _ => [(0,0)]
  | _+1, m, f, w =>
    let tail := pairs (m ∘ Fin.succ) (f ∘ Fin.succ) (w ∘ Fin.succ)
    (List.range (m 0 + 1)).flatMap fun a =>
      tail.map fun p => (a * f 0 + p.1, a * w 0 + p.2)

private theorem pairs_complete {d} (m f w z : Fin d → ℕ) (h : ∀ j, z j ≤ m j) :
    (∑ j, z j * f j, ∑ j, z j * w j) ∈ pairs m f w := by
  induction d with
  | zero => simp [pairs]
  | succ d ih =>
    simp only [Fin.sum_univ_succ, pairs, List.mem_flatMap, List.mem_range, List.mem_map]
    refine ⟨z 0, Nat.lt_succ_of_le (h 0), _, ih (m ∘ Fin.succ) (f ∘ Fin.succ)
      (w ∘ Fin.succ) (z ∘ Fin.succ) (fun j => h j.succ), rfl⟩

def codes (f w : Class → ℕ) (lo hi : ℕ) : List ℕ :=
  ((pairs stock f w).filter fun p => lo ≤ p.1 && p.1 ≤ hi).map Prod.snd

private theorem codes_complete (S : Finset Item) (f w : Class → ℕ) {lo hi : ℕ}
    (h₁ : lo ≤ score f S) (h₂ : score f S ≤ hi) : score w S ∈ codes f w lo hi := by
  have hp := pairs_complete stock f w (counts S) (counts_le S)
  rw [← score_eq, ← score_eq] at hp
  exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hp, by simp [h₁,h₂]⟩, rfl⟩

/-- Minkowski addition of a list of codes to a set represented by its bit mask. -/
def advance (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (mask <<< k) ||| advance mask ks

private theorem advance_sound {mask i k : ℕ} (hi : mask.testBit i = true)
    {ks : List ℕ} (hk : k ∈ ks) : (advance mask ks).testBit (i+k) = true := by
  induction ks with
  | nil => simp at hk
  | cons j js ih =>
    rw [advance, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hk with rfl | h
    · left
      simp [Nat.testBit_shiftLeft, hi]
    · exact Or.inr (ih h)

/-- Linear projections of the paper's class counts. Only necessity of the code
equation is used, so the projection need not be injective. -/
def goodsCode : Class → ℕ := ![2,70,14,1,490,19600,2450,70]
def choresCode : Class → ℕ := ![4,96,1,576,2304,16,16,96]

def fiveMask (r c : List ℕ) := advance (advance (advance (advance (advance 1 r) r) c) c) c

theorem mask_sound (r c w : Class → ℕ) (lo hi : ℕ) (A : Allocation 5 18)
    (h : ∀ i, lo ≤ score (profile r c i) (bundle A i) ∧
      score (profile r c i) (bundle A i) ≤ hi) :
    (fiveMask (codes r w lo hi) (codes c w lo hi)).testBit (score w Finset.univ) = true := by
  have mem (i : Agent) := codes_complete (bundle A i) (profile r c i) w (h i).1 (h i).2
  have h0 := advance_sound (mask := 1) (i := 0) (by decide) (mem 0)
  have h1 := advance_sound h0 (mem 1)
  have h2 := advance_sound h1 (mem 2)
  have h3 := advance_sound h2 (mem 3)
  have h4 := advance_sound h3 (mem 4)
  change (fiveMask (codes r w lo hi) (codes c w lo hi)).testBit _ = true at h4
  convert h4 using 2
  have eqn := sum_bundles (w ∘ letter) A
  change ∑ i, score w (bundle A i) = score w Finset.univ at eqn
  rw [← eqn, Fin.sum_univ_five]
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem goods_test :
    (fiveMask (codes goodsR goodsCode 135 151) (codes goodsC goodsCode 135 151)).testBit
      (score goodsCode Finset.univ) = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem chores_test :
    (fiveMask (codes choresR choresCode 428 517) (codes choresC choresCode 428 517)).testBit
      (score choresCode Finset.univ) = false := by decide +kernel

theorem score_mono (S : Finset Item) {f g : Class → ℕ} (h : ∀ k, f k ≤ g k) :
    score f S ≤ score g S := Finset.sum_le_sum fun e _ => h (letter e)

theorem bound_each {f : Agent → ℕ} {lo hi : ℕ} (h : ∀ i, lo ≤ f i)
    (ht : ∑ i, f i ≤ hi) (i : Agent) : f i + 4 * lo ≤ hi := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one] at ht
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have cases5 : ∀ j : Agent, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;> change f 0 + (f 1 + (f 2 + (f 3 + f 4))) ≤ hi at ht <;> omega

theorem bound_each_lower {f : Agent → ℕ} {lo hi : ℕ} (h : ∀ i, f i ≤ hi)
    (ht : lo ≤ ∑ i, f i) (i : Agent) : lo ≤ f i + 4 * hi := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one] at ht
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have cases5 : ∀ j : Agent, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl <;> change lo ≤ f 0 + (f 1 + (f 2 + (f 3 + f 4))) at ht <;> omega

theorem goods_obstruction (A : Allocation 5 18) :
    ∃ i, score (profile goodsR goodsC i) (bundle A i) ≤ 134 := by
  by_contra! h
  let f := fun i => score (profile goodsR goodsC i) (bundle A i)
  have hl (i) : 135 ≤ f i := h i
  let u := fun k => max (goodsR k) (goodsC k)
  have ht : ∑ i, f i ≤ 691 := calc
    _ ≤ ∑ i, score u (bundle A i) := by
      apply Finset.sum_le_sum
      intro i _
      apply score_mono
      intro k
      simp only [profile, u]
      split <;> simp
    _ = score u Finset.univ := sum_bundles (u ∘ letter) A
    _ = 691 := by decide
  have ht' := mask_sound goodsR goodsC goodsCode 135 151 A fun i =>
    ⟨hl i, by have := bound_each hl ht i; change f i ≤ 151; omega⟩
  simp [goods_test] at ht'

theorem chores_obstruction (A : Allocation 5 18) :
    ∃ i, 518 ≤ score (profile choresR choresC i) (bundle A i) := by
  by_contra! h
  let f := fun i => score (profile choresR choresC i) (bundle A i)
  have hh (i) : f i ≤ 517 := Nat.le_of_lt_succ (h i)
  let u := fun k => min (choresR k) (choresC k)
  have ht : 2496 ≤ ∑ i, f i := calc
    2496 = score u Finset.univ := by decide
    _ = ∑ i, score u (bundle A i) := (sum_bundles (u ∘ letter) A).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      apply score_mono
      intro k
      simp only [profile, u]
      split <;> simp
  have ht' := mask_sound choresR choresC choresCode 428 517 A fun i =>
    ⟨by have := bound_each_lower hh ht i; change 428 ≤ f i; omega, hh i⟩
  simp [chores_test] at ht'

/-- Exact feasible ratios, including the attained endpoints. -/
theorem goods_exact (a : ℝ) : (∃ A, isGoodsAlphaMMS goods a A) ↔ a ≤ 67 / 68 := by
  constructor
  · rintro ⟨A, h⟩
    obtain ⟨i, hi⟩ := goods_obstruction A
    have h' := h i
    rw [goods_share, score_cast] at h'
    have : (score (profile goodsR goodsC i) (bundle A i) : ℝ) ≤ 134 := by exact_mod_cast hi
    linarith
  · intro h
    refine ⟨goodsWitness, fun i => ?_⟩
    have hh := achieves_goods i
    rw [goods_share] at hh ⊢
    linarith

theorem chores_exact (a : ℝ) : (∃ A, isChoresAlphaMMS chores a A) ↔ 74 / 73 ≤ a := by
  constructor
  · rintro ⟨A, h⟩
    obtain ⟨i, hi⟩ := chores_obstruction A
    have h' := h i
    rw [chores_share, score_cast] at h'
    have : 518 ≤ (score (profile choresR choresC i) (bundle A i) : ℝ) := by exact_mod_cast hi
    linarith
  · intro h
    refine ⟨choresWitness, fun i => ?_⟩
    have hh := achieves_chores i
    rw [chores_share] at hh ⊢
    linarith

theorem nonnegative (i : Agent) (e : Item) : 0 ≤ goods i e ∧ 0 ≤ chores i e :=
  ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩


#print axioms score_cast
#print axioms witness_shares
#print axioms goods_share
#print axioms chores_share
#print axioms achieves_goods
#print axioms achieves_chores
#print axioms counts_le
#print axioms score_eq
#print axioms pairs_complete
#print axioms codes_complete
#print axioms advance_sound
#print axioms mask_sound
#print axioms goods_test
#print axioms chores_test
#print axioms score_mono
#print axioms bound_each
#print axioms bound_each_lower
#print axioms goods_obstruction
#print axioms chores_obstruction
#print axioms goods_exact
#print axioms chores_exact
#print axioms nonnegative

end MMS.Five

/-! ## Five-agent inventory and witness scores -/

namespace MMS.Five

/-- Paper-table codes, with one hexadecimal digit per class. -/
def hexadecimal (j : Class) := 16^j.val

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem candidate_counts :
    (pairs stock goodsR hexadecimal).length = 8192 ∧
    (codes goodsR hexadecimal 135 151).length = 150 ∧ (codes goodsC hexadecimal 135 151).length = 150 ∧
    (codes choresR hexadecimal 428 517).length = 174 ∧ (codes choresC hexadecimal 428 517).length = 168 := by
  decide +kernel

theorem attained_scores : ∀ i : Agent,
    score (profile goodsR goodsC i) (bundle goodsWitness i) = ![134,136,134,136,134] i ∧
    score (profile choresR choresC i) (bundle choresWitness i) = ![504,511,497,518,518] i := by decide


#print axioms candidate_counts
#print axioms attained_scores

end MMS.Five

/-! ## Five-agent comparison with reversed perturbations -/

namespace MMS.Five

/-- Section 4's comparison with the five-agent specialization of the earlier
row/column instance. The signs of its perturbations are reversed for costs. -/
def legacyGoodsR : Class → ℕ := ![75,5,60,105,65,49,49,34]
def legacyGoodsC : Class → ℕ := ![75,4,60,105,64,50,50,34]
def legacyChoresR : Class → ℕ := ![75,5,60,105,65,51,51,26]
def legacyChoresC : Class → ℕ := ![75,6,60,105,66,50,50,26]

theorem legacy_shares (i : Agent) : goodsMMS (valuation legacyGoodsR legacyGoodsC) i=230 ∧
    choresMMS (valuation legacyChoresR legacyChoresC) i=230 := by
  have h : ∀ k j : Agent,
      score (profile legacyGoodsR legacyGoodsC k) (bundle (ownerPartition k) j) = 230 ∧
      score (profile legacyChoresR legacyChoresC k) (bundle (ownerPartition k) j) = 230 := by decide
  constructor
  · apply (equipartition_mms _ i (ownerPartition i) _ ?_).1
    intro j
    rw [score_cast,(h i j).1]; norm_num
  · apply (equipartition_mms _ i (ownerPartition i) _ ?_).2
    intro j
    rw [score_cast,(h i j).2]; norm_num

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem legacy_losses (A : Allocation 5 18) :
    (∃ i, score (profile legacyGoodsR legacyGoodsC i) (bundle A i) ≤ 229) ∧
    (∃ i, 231 ≤ score (profile legacyChoresR legacyChoresC i) (bundle A i)) := by
  constructor
  · by_contra! h
    let f := fun i => score (profile legacyGoodsR legacyGoodsC i) (bundle A i)
    have hl (i) : 230 ≤ f i := h i
    let u := fun k => max (legacyGoodsR k) (legacyGoodsC k)
    have ht : ∑ i, f i ≤ 1154 := calc
      _ ≤ ∑ i, score u (bundle A i) := Finset.sum_le_sum fun i _ =>
        score_mono _ (fun k => by simp only [profile,u]; split <;> simp)
      _ = score u Finset.univ := sum_bundles (u ∘ letter) A
      _ = 1154 := by decide
    let w : Class → ℕ := ![294,411,231,41,440,431,139,292]
    have he := mask_sound legacyGoodsR legacyGoodsC w 230 234 A fun i =>
      ⟨hl i, by have := bound_each hl ht i; change f i ≤ 234; omega⟩
    have hn : (fiveMask (codes legacyGoodsR w 230 234) (codes legacyGoodsC w 230 234)).testBit
        (score w Finset.univ) = false := by decide +kernel
    simp [hn] at he
  · by_contra! h
    let f := fun i => score (profile legacyChoresR legacyChoresC i) (bundle A i)
    have hh (i) : f i ≤ 230 := Nat.le_of_lt_succ (h i)
    let u := fun k => min (legacyChoresR k) (legacyChoresC k)
    have ht : 1146 ≤ ∑ i, f i := calc
      1146 = score u Finset.univ := by decide
      _ = ∑ i, score u (bundle A i) := (sum_bundles (u ∘ letter) A).symm
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        score_mono _ (fun k => by simp only [profile,u]; split <;> simp)
    let w : Class → ℕ := ![33,118,14,9,18,75,47,81]
    have he := mask_sound legacyChoresR legacyChoresC w 226 230 A fun i =>
      ⟨by have := bound_each_lower hh ht i; change 226 ≤ f i; omega,hh i⟩
    have hn : (fiveMask (codes legacyChoresR w 226 230) (codes legacyChoresC w 226 230)).testBit
        (score w Finset.univ) = false := by decide +kernel
    simp [hn] at he

theorem shortfall_factors :
    ((1/68)/(1/230) : ℝ) = 115/34 ∧ ((1/73)/(1/230) : ℝ) = 230/73 := by norm_num


#print axioms legacy_shares
#print axioms legacy_losses
#print axioms shortfall_factors

end MMS.Five

/-! ## The partially expanded tree and its two canonical layouts -/

namespace MMS.Large

inductive Tree | leaf | fork (left right : Tree)
deriving DecidableEq

def Tree.leaves : Tree → ℕ
  | .leaf => 1
  | .fork l r => l.leaves + r.leaves

/-- Complete levels followed by the first s splits on the last level. -/
def tree : ℕ → ℕ → Tree
  | 0,s => if s = 0 then .leaf else .fork .leaf .leaf
  | d+1,s => .fork (tree d (min s (2^d))) (tree d (s-2^d))

theorem tree_leaves (d s : ℕ) (hs : s ≤ 2^d) : (tree d s).leaves = 2^d + s := by
  induction d generalizing s with
  | zero =>
    simp only [pow_zero] at hs ⊢
    interval_cases s <;> rfl
  | succ d ih =>
    simp only [tree, Tree.leaves, pow_succ] at *
    rw [ih _ (min_le_right ..), ih _ (by omega)]
    omega

inductive Row | top | mid (k : ℕ) (anchor : Fin 3) | bottom (k : ℕ) | dummy
deriving DecidableEq
inductive Kind | a | s | big
deriving DecidableEq
inductive Piece | main (k : ℕ) (kind : Kind) | filler (r : Row) | pad
deriving DecidableEq

def branchRows (k : ℕ) : Tree → List Row
  | .leaf => [.bottom k]
  | .fork l r => [.mid k 0, .mid k 1, .mid k 2] ++ branchRows (k+1) l ++ branchRows (k+1) r

theorem branch_length (k : ℕ) (u : Tree) : (branchRows k u).length + 3 = 4*u.leaves := by
  induction u generalizing k with
  | leaf => rfl
  | fork l r hl hr =>
    simp [branchRows, Tree.leaves]
    have := hl (k+1)
    have := hr (k+1)
    omega

def b (n : ℕ) := (n+2)/4
def depth (n : ℕ) := (b n - 1).log2 + 1
def W (n : ℕ) := 24*depth n + 17
def delta (n : ℕ) := (n+2)%4
def familyTree (n : ℕ) := tree (depth n-1) (b n-2^(depth n-1))
def rows (n : ℕ) := Row.top :: (branchRows 0 (familyTree n) ++ List.replicate (delta n) Row.dummy)

theorem size_bounds {n : ℕ} (hn : 1026 ≤ n) :
    2^(depth n-1) < b n ∧ b n ≤ 2*2^(depth n-1) ∧ 9 ≤ depth n ∧
    2^(depth n+1) < n := by
  have hb : 257 ≤ b n := by unfold b; omega
  have hl := Nat.log2_self_le (n := b n - 1) (by omega)
  have hu := Nat.lt_log2_self (n := b n - 1)
  have hd : 8 ≤ (b n-1).log2 := (Nat.le_log2 (by omega)).2 (show 256 ≤ b n-1 by omega)
  simp only [depth, Nat.add_sub_cancel, pow_succ] at *
  unfold b at *
  omega

theorem rows_length {n : ℕ} (hn : 1026 ≤ n) : (rows n).length = n := by
  obtain ⟨hp,hb,_,_⟩ := size_bounds hn
  have h := tree_leaves (depth n-1) (b n-2^(depth n-1)) (by omega)
  change (familyTree n).leaves = _ at h
  have h' := branch_length 0 (familyTree n)
  rw [h] at h'
  simp only [rows,List.length_cons,List.length_append,List.length_replicate]
  unfold b delta at *
  omega

def legal (d : ℕ) : Row → Prop
  | .bottom k => k ≤ d ∧ d ≤ k+1
  | .mid k _ => k < d
  | _ => True

private theorem legal_branch {k d s : ℕ} (r : Row) (hr : r ∈ branchRows k (tree d s)) :
    legal (k+d+1) r := by
  induction d generalizing k s with
  | zero =>
    by_cases h : s = 0
    · simp [tree,h,branchRows] at hr
      subst r
      simp [legal]
    · simp [tree,h,branchRows] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [legal]
  | succ d ih =>
    simp [tree, branchRows] at hr
    rcases hr with rfl | rfl | rfl | hl | hr
    · simp [legal]
    · simp [legal]
    · simp [legal]
    · convert ih hl using 1
      omega
    · convert ih hr using 1
      omega

theorem legal_rows {n : ℕ} (r : Row) (hr : r ∈ rows n) : legal (depth n) r := by
  simp only [rows, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | hb | hd
  · trivial
  · simpa [depth] using legal_branch r hb
  · have := List.eq_of_mem_replicate hd
    subst r
    trivial

def remFamily (t : Bool) : ℕ → Bool
  | 0 => !t
  | k+1 => !(remFamily t k)

@[simp] theorem rem_flip (t : Bool) (k : ℕ) : remFamily (!t) k = !remFamily t k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [remFamily, ih]

def main (k : ℕ) (fam : Bool) (slot : Fin 3) : Piece :=
  .main k (if fam then (if slot = 2 then .big else .s) else .a)

/-- Intermediate rows take S with S,L and L with S,S, or A with A,A. -/
def cells (t : Bool) : Row → Fin 4 → Piece
  | .top => ![.filler .top, main 0 t 0, main 0 t 1, main 0 t 2]
  | .bottom k => ![.filler (.bottom k), main k (remFamily t k) 0,
      main k (remFamily t k) 1, main k (remFamily t k) 2]
  | .mid k a =>
    let f := remFamily t k
    ![.filler (.mid k a), main k f a, main (k+1) f 0, main (k+1) f (if a=2 then 1 else 2)]
  | .dummy => ![.filler .dummy,.pad,.pad,.pad]

def rowAt {n} (hn : 1026 ≤ n) (j : Fin n) := (rows n)[j.val]'(by rw [rows_length hn]; exact j.isLt)
def address {n : ℕ} : Fin (4*n) ≃ Fin 4 × Fin n := finProdFinEquiv.symm
def tag {n} (hn : 1026 ≤ n) (t : Bool) (e : Fin (4*n)) :=
  cells t (rowAt hn (address e).2) (address e).1

def foldRows {R : Type*} [AddCommMonoid R] (f : Piece → R) (t : Bool) (r : Row) :=
  ∑ a, f (cells t r a)

def triple {R : Type*} [AddCommMonoid R] (f : Piece → R) (k : ℕ) (t : Bool) :=
  f (main k t 0) + f (main k t 1) + f (main k t 2)

private theorem branch_exchange {R : Type*} [AddCommGroup R] (f : Piece → R)
    (t : Bool) (k : ℕ) (u : Tree) :
    ((branchRows k u).map (foldRows f t)).sum - ((branchRows k u).map (foldRows f (!t))).sum =
      triple f k (remFamily t k) - triple f k (!remFamily t k) := by
  induction u generalizing k with
  | leaf =>
    simp [branchRows, foldRows, cells, Fin.sum_univ_four, triple]
    abel
  | fork l r hl hr =>
    have h1 := hl (k+1)
    have h2 := hr (k+1)
    simp only [remFamily, Bool.not_not] at h1 h2
    simp only [branchRows, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    simp only [foldRows, cells, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, rem_flip]
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp [triple, main, h02, h12] at h1 h2 ⊢
    linear_combination (norm := abel) h1 + h2

theorem rows_exchange {R : Type*} [AddCommGroup R] (f : Piece → R) (n : ℕ) (t : Bool) :
    ((rows n).map (foldRows f t)).sum = ((rows n).map (foldRows f (!t))).sum := by
  have h := branch_exchange f t 0 (familyTree n)
  simp only [rows, List.map_cons,List.map_append,List.sum_cons,List.sum_append,
    List.map_replicate,List.sum_replicate]
  simp only [foldRows,cells,Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  simp only [remFamily,Bool.not_not,triple] at h
  simp at *
  linear_combination (norm := abel) h


#print axioms tree_leaves
#print axioms branch_length
#print axioms size_bounds
#print axioms rows_length
#print axioms legal_branch
#print axioms legal_rows
#print axioms rem_flip
#print axioms branch_exchange
#print axioms rows_exchange

end MMS.Large

/-! ## Matching individual copies and evaluating the canonical bundles -/

namespace MMS.Large

theorem rowAt_mem {n} (hn : 1026 ≤ n) (j : Fin n) : rowAt hn j ∈ rows n :=
  List.get_mem _ _

theorem sum_rows {n} (hn : 1026 ≤ n) {R : Type*} [AddCommMonoid R] (f : Row → R) :
    ∑ j, f (rowAt hn j) = ((rows n).map f).sum := by
  let e : Fin n ≃ Fin (rows n).length := finCongr (rows_length hn).symm
  calc
    _ = ∑ j : Fin (rows n).length, f ((rows n).get j) := e.sum_comp (f ∘ (rows n).get)
    _ = _ := by simpa only [List.map_ofFn, List.sum_ofFn,Function.comp_apply] using congrArg (fun xs => (xs.map f).sum) (List.ofFn_get (rows n))

theorem sum_tag {n} (hn : 1026 ≤ n) {R : Type*} [AddCommMonoid R] (t : Bool) (f : Piece → R) :
    ∑ e, f (tag hn t e) = ((rows n).map (foldRows f t)).sum := by
  unfold tag
  rw [Equiv.sum_comp address (fun p => f (cells t (rowAt hn p.2) p.1)),
    Fintype.sum_prod_type, Finset.sum_comm]
  exact sum_rows hn (foldRows f t)

theorem matching {n} (hn : 1026 ≤ n) (t : Bool) :
    ∃ σ : Equiv.Perm (Fin (4*n)), ∀ e, tag hn t (σ e) = tag hn false e := by
  have hh (p : Piece) : Fintype.card {e // tag hn false e = p} =
      Fintype.card {e // tag hn t e = p} := by
    simp only [Fintype.card_subtype, Finset.card_filter]
    cases t with
    | false => rfl
    | true =>
      have h := rows_exchange (fun q => if q=p then (1:ℤ) else 0) n false
      rw [← sum_tag hn, ← sum_tag hn] at h
      exact_mod_cast h
  let E := fun p => Fintype.equivOfCardEq (hh p)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

noncomputable def layout {n} (hn : 1026 ≤ n) (t : Bool) : Fin (4*n) ≃ Fin 4 × Fin n :=
  (matching hn t).choose.trans address

noncomputable def partition {n} (hn : 1026 ≤ n) (t : Bool) : Allocation n (4*n) :=
  fun e => (layout hn t e).2

theorem partition_sum {n} (hn : 1026 ≤ n) (t : Bool) {R : Type*} [AddCommMonoid R]
    (f : Piece → R) (j : Fin n) :
    ∑ e ∈ bundle (partition hn t) j, f (tag hn false e) = foldRows f t (rowAt hn j) := by
  have hm := (matching hn t).choose_spec
  have hx e : tag hn false e = cells t (rowAt hn (layout hn t e).2) (layout hn t e).1 :=
    (hm e).symm
  unfold bundle
  rw [Finset.sum_filter]
  simp only [partition, hx]
  rw [Equiv.sum_comp (layout hn t) (fun p => if p.2 = j then f (cells t (rowAt hn p.2) p.1) else 0),
    Fintype.sum_prod_type]
  simp [foldRows]

def offset : Kind → ℤ | .a => 3 | .s => 2 | .big => 5
def family : Kind → Bool | .a => false | _ => true

def weight (n : ℕ) : Piece → ℤ
  | .main k kind => 8*k + offset kind
  | .filler .top => W n - (9:ℤ)
  | .filler (.bottom k) => W n - (9:ℤ) - 24*k
  | .filler (.mid k _) => W n - (9:ℤ) - 8*(3*(k:ℤ)+2)
  | .filler .dummy => W n
  | .pad => 0

@[simp] theorem fold_top {R : Type*} [AddCommMonoid R] (f : Piece → R) (t : Bool) :
    foldRows f t .top = f (.filler .top) + f (main 0 t 0) + f (main 0 t 1) + f (main 0 t 2) := by
  rw [foldRows, Fin.sum_univ_four]; rfl

@[simp] theorem fold_bottom {R : Type*} [AddCommMonoid R] (f : Piece → R) (t : Bool) (k : ℕ) :
    foldRows f t (.bottom k) = f (.filler (.bottom k)) + f (main k (remFamily t k) 0) +
      f (main k (remFamily t k) 1) + f (main k (remFamily t k) 2) := by
  rw [foldRows, Fin.sum_univ_four]; rfl

@[simp] theorem fold_mid {R : Type*} [AddCommMonoid R] (f : Piece → R) (t : Bool) (k : ℕ) (a : Fin 3) :
    foldRows f t (.mid k a) = f (.filler (.mid k a)) + f (main k (remFamily t k) a) +
      f (main (k+1) (remFamily t k) 0) + f (main (k+1) (remFamily t k) (if a=2 then 1 else 2)) := by
  rw [foldRows, Fin.sum_univ_four]; rfl

@[simp] theorem fold_dummy {R : Type*} [AddCommMonoid R] (f : Piece → R) (t : Bool) :
    foldRows f t .dummy = f (.filler .dummy) + f .pad + f .pad + f .pad := by
  rw [foldRows, Fin.sum_univ_four]; rfl

theorem canonical_weight (n : ℕ) (t : Bool) (r : Row) :
    foldRows (weight n) t r = W n := by
  cases r with
  | top => cases t <;> simp (config := { decide := true }) [main, weight, offset] <;> ring
  | dummy => simp [weight]
  | bottom k =>
    cases h : remFamily t k <;>
      simp (config := { decide := true }) [h,main,weight,offset] <;> ring
  | mid k a =>
    have cases3 : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide
    rcases cases3 a with rfl | rfl | rfl <;> cases h : remFamily t k <;>
      simp (config := { decide := true }) [h,main,weight,offset] <;> ring

noncomputable def eps (d : ℕ) : ℝ := 12 / 2^d
noncomputable def T (n : ℕ) : ℝ := 1 + eps (depth n)
noncomputable def gap (n : ℕ) : ℝ := 1 - eps (depth n)
noncomputable def alt (k : ℕ) : ℝ := (-1:ℝ)^k / 3
noncomputable def x (k : ℕ) : ℝ := alt k + if k=0 then 0 else 2/2^k

noncomputable def ownerMain : Row → ℝ
  | .top => 3*max (-x 0) 0
  | .mid k _ => max (x k) 0 + 2*max (-x (k+1)) 0
  | .bottom k => 3*max (x k) 0
  | .dummy => 0

noncomputable def deficit (n : ℕ) (t : Bool) : Piece → ℝ
  | .main k kind => if family kind = remFamily t k then max (x k) 0 else max (-x k) 0
  | .filler r => T n - ownerMain r
  | .pad => 0

noncomputable def difference (z : ℕ → ℝ) : Row → ℝ
  | .top => 3*z 0
  | .mid k _ => 2*z (k+1) - z k
  | .bottom k => -3*z k
  | .dummy => 0

@[simp] theorem main_deficit (n : ℕ) (t f : Bool) (k : ℕ) (j : Fin 3) :
    deficit n t (main k f j) = if f = remFamily t k then max (x k) 0 else max (-x k) 0 := by
  cases f <;> by_cases hj : j=2 <;> simp [main,deficit,family,hj]

@[simp] theorem deficit_filler (n : ℕ) (t : Bool) (r : Row) :
    deficit n t (.filler r) = T n - ownerMain r := rfl

theorem canonical_deficit (n : ℕ) (t : Bool) (r : Row) :
    foldRows (deficit n t) t r = T n ∧
    foldRows (deficit n (!t)) t r = T n + difference x r := by
  have pospart (u : ℝ) : max u 0 - max (-u) 0 = u := by rcases le_total u 0 with h | h <;> simp [h]
  cases r with
  | top =>
    cases t <;> simp [ownerMain,difference,remFamily] <;> constructor <;> linarith [pospart (x 0)]
  | dummy => simp [deficit,ownerMain,difference]
  | bottom k =>
    cases h : remFamily t k <;>
      simp [ownerMain,difference,h] <;> constructor <;>
      linarith [pospart (x k)]
  | mid k a =>
    cases h : remFamily t k <;>
      simp [ownerMain,difference,remFamily,h] <;> constructor <;>
      linarith [pospart (x k),pospart (x (k+1))]

def typeOf {n : ℕ} (i : Fin n) : Bool := decide (n/2 ≤ i.val)
noncomputable def goods {n} (hn : 1026 ≤ n) : Valuation n (4*n) := fun i e =>
  2 * (weight n (tag hn false e) : ℝ) - deficit n (typeOf i) (tag hn false e)
noncomputable def chores {n} (hn : 1026 ≤ n) : Valuation n (4*n) := fun i e =>
  2 * (weight n (tag hn false e) : ℝ) + deficit n (typeOf i) (tag hn false e)

theorem shares {n} (hn : 1026 ≤ n) (i : Fin n) :
    goodsMMS (goods hn) i = 2*(W n:ℝ)-T n ∧ choresMMS (chores hn) i = 2*(W n:ℝ)+T n := by
  let t := typeOf i
  have w (j : Fin n) : ∑ e ∈ bundle (partition hn t) j, (weight n (tag hn false e) : ℝ) = W n := by
    exact_mod_cast (partition_sum hn t (weight n) j).trans (canonical_weight n t _)
  have d (j : Fin n) := (partition_sum hn t (deficit n t) j).trans (canonical_deficit n t _).1
  constructor
  · apply (equipartition_mms _ i (partition hn t) _ ?_).1
    intro j
    simp only [bundleValue,goods,Finset.sum_sub_distrib, ← Finset.mul_sum, w, ← d j]
    rfl
  · apply (equipartition_mms _ i (partition hn t) _ ?_).2
    intro j
    simp only [bundleValue,chores,Finset.sum_add_distrib, ← Finset.mul_sum, w, ← d j]
    rfl


#print axioms rowAt_mem
#print axioms sum_rows
#print axioms sum_tag
#print axioms matching
#print axioms partition_sum
#print axioms fold_top
#print axioms fold_bottom
#print axioms fold_mid
#print axioms fold_dummy
#print axioms canonical_weight
#print axioms main_deficit
#print axioms deficit_filler
#print axioms canonical_deficit
#print axioms shares

end MMS.Large

/-! ## Bounds on the item deficits and nonnegativity of the profiles -/

namespace MMS.Large

theorem eps_bounds {n} (hn : 1026 ≤ n) : 0 < eps (depth n) ∧ eps (depth n) < 1 := by
  have hd := (size_bounds hn).2.2.1
  have hp : (512:ℝ) ≤ 2^(depth n) :=
    calc (512:ℝ) = 2^9 := by norm_num
         _ ≤ _ := pow_le_pow_right₀ (by norm_num) hd
  exact ⟨by unfold eps; positivity, (div_lt_one (by positivity)).2 (by linarith)⟩

theorem alt_cases (k : ℕ) : alt k = 1/3 ∨ alt k = -(1/3) := by
  rcases neg_one_pow_eq_or ℝ k with h | h <;> norm_num [alt,h]

theorem alt_succ (k : ℕ) : alt (k+1) = -alt k := by simp [alt,pow_succ,neg_div]

theorem pert_bottom {k d : ℕ} (hk : d ≤ k+1) : 3*(2/(2:ℝ)^k) ≤ eps d := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
  rw [pow_succ] at h
  unfold eps
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem owner_bound {n} (hn : 1026 ≤ n) {r} (hr : legal (depth n) r) :
    0 ≤ ownerMain r ∧ ownerMain r ≤ T n := by
  have he := (eps_bounds hn).1
  have ht : 1 < T n := by unfold T; linarith
  cases r with
  | dummy => simp [ownerMain]; linarith
  | top => norm_num [ownerMain,x,alt]; linarith
  | bottom k =>
    obtain ⟨_,hk⟩ := hr
    have hpos : 0 < (2:ℝ)/2^k := by positivity
    have h0 : k ≠ 0 := by have := (size_bounds hn).2.2.1; omega
    have hb := pert_bottom hk
    constructor
    · unfold ownerMain; positivity
    · change 3 * max (x k) 0 ≤ 1 + eps (depth n)
      rw [x,if_neg h0]
      rcases max_choice (alt k + 2 / 2^k) 0 with h | h <;> rw [h] <;>
        rcases alt_cases k with ha | ha <;> linarith
  | mid k a =>
    constructor
    · unfold ownerMain; positivity
    · by_cases hk : k ≤ 2
      · interval_cases k <;> norm_num [ownerMain,x,alt] <;> linarith
      · have hp := pow_le_pow_right₀ (a:=(2:ℝ)) (by norm_num) (show 3 ≤ k by omega)
        norm_num at hp
        have upper : 2/(2:ℝ)^k ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; linarith
        have positive : 0 < 2/(2:ℝ)^k := by positivity
        have half : 2/(2:ℝ)^(k+1) = (2/2^k)/2 := by rw [pow_succ, div_mul_eq_div_div]
        simp only [ownerMain,x,if_neg (show k ≠ 0 by omega),if_neg (Nat.succ_ne_zero k),
          half,alt_succ]
        rcases alt_cases k with ha | ha <;> rw [ha] <;> grind

def valid (n : ℕ) : Piece → Prop
  | .pad => True
  | .filler r => legal (depth n) r
  | .main k _ => k ≤ depth n

theorem cell_valid {n r} (hr : legal (depth n) r) (t : Bool) (a : Fin 4) :
    valid n (cells t r a) := by
  have h4 : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by decide
  rcases h4 a with rfl | rfl | rfl | rfl <;> cases r <;>
    simp [cells, Matrix.cons_val_two, Matrix.cons_val_three, valid,main,legal] at * <;> omega

theorem tag_valid {n} (hn : 1026 ≤ n) (t : Bool) (e : Fin (4*n)) : valid n (tag hn t e) :=
  cell_valid (legal_rows _ (rowAt_mem hn _)) _ _

theorem deficit_nonneg {n} (hn : 1026 ≤ n) (t : Bool) (p : Piece) (hp : valid n p) :
    0 ≤ deficit n t p := by
  cases p with
  | pad => exact le_rfl
  | filler r => exact sub_nonneg.mpr (owner_bound hn hp).2
  | main k kind => simp only [deficit]; split <;> exact le_max_right _ _

theorem deficit_bounds {n} (hn : 1026 ≤ n) (t : Bool) (e : Fin (4*n)) :
    0 ≤ deficit n t (tag hn false e) ∧ deficit n t (tag hn false e) ≤ T n := by
  have h (z : Fin (4*n)) := deficit_nonneg hn t _ (tag_valid hn false z)
  refine ⟨h e, ?_⟩
  let j := partition hn t e
  have hm : e ∈ bundle (partition hn t) j := by simp [bundle,j]
  exact (Finset.single_le_sum (fun z _ => h z) hm).trans_eq
    ((partition_sum hn t _ j).trans (canonical_deficit n t _).1)

theorem weight_lower {n} {p} (hp : valid n p) (h : p ≠ .pad) :
    2 ≤ weight n p := by
  cases p with
  | pad => contradiction
  | main k kind => cases kind <;> simp [weight,offset] <;> omega
  | filler r =>
    cases r <;> simp [valid,legal] at hp <;> simp [weight,W] <;> omega

theorem profiles_nonnegative {n} (hn : 1026 ≤ n) (i : Fin n) (e : Fin (4*n)) :
    0 ≤ goods hn i e ∧ 0 ≤ chores hn i e := by
  obtain ⟨h₁,h₂⟩ := deficit_bounds hn (typeOf i) e
  have h₃ := (eps_bounds hn).2
  unfold T at h₂
  by_cases hp : tag hn false e = .pad
  · simp [goods, chores,hp,weight,deficit]
  · have hw : (2:ℝ) ≤ weight n (tag hn false e) := by
      exact_mod_cast weight_lower (tag_valid hn false e) hp
    unfold goods chores
    constructor <;> linarith


#print axioms eps_bounds
#print axioms alt_cases
#print axioms alt_succ
#print axioms pert_bottom
#print axioms owner_bound
#print axioms cell_valid
#print axioms tag_valid
#print axioms deficit_nonneg
#print axioms deficit_bounds
#print axioms weight_lower
#print axioms profiles_nonnegative

end MMS.Large

/-! ## Residues and the number of main items and fillers per bundle -/

namespace MMS.Large

/-- A bundle with its zero-weight padding suppressed. -/
structure Bag where
  fills : List Row
  mains : List (ℕ × Kind)

def collect : List Piece → Bag
  | [] => ⟨[],[]⟩
  | p::ps =>
    let B := collect ps
    match p with
    | .pad => B
    | .filler r => {B with fills := r :: B.fills}
    | .main k kind => {B with mains := (k,kind) :: B.mains}

def Bag.eval {R : Type*} [AddCommMonoid R] (B : Bag) (f : Piece → R) :=
  (B.fills.map (fun r => f (.filler r))).sum + (B.mains.map (fun (k,v) => f (.main k v))).sum

theorem eval_collect {R : Type*} [AddCommMonoid R] (xs : List Piece) (f : Piece → R) (h : f .pad = 0) :
    (collect xs).eval f = (xs.map f).sum := by
  induction xs with
  | nil => simp [collect,Bag.eval]
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons, ← ih]
    cases p <;> simp [collect,Bag.eval,h,add_assoc,add_left_comm]

noncomputable def bag {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (j : Fin n) :=
  collect (((bundle A j).toList).map (tag hn false))

theorem bag_sum {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (j : Fin n)
    {R : Type*} [AddCommMonoid R] (f : Piece → R) (h : f .pad = 0) :
    (bag hn A j).eval f = ∑ e ∈ bundle A j, f (tag hn false e) := by
  rw [bag,eval_collect _ _ h,List.map_map]
  simp

theorem conservation {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (t : Bool)
    {R : Type*} [AddCommGroup R] (f : Piece → R) (h : f .pad = 0) :
    ∑ j, (bag hn A j).eval f = ∑ j, foldRows f t (rowAt hn j) := by
  simp only [bag_sum hn A _ f h]
  rw [sum_bundles, sum_tag, sum_rows]
  cases t with
  | false => rfl
  | true => exact rows_exchange f n false

def mass : Piece → ℤ
  | .main .. => 1
  | .filler .dummy => 3
  | _ => 0

def fillerFn {R} [Zero R] (f : Row → R) : Piece → R
  | .filler r => f r
  | _ => 0

@[simp] theorem fold_filler {R : Type*} [AddCommMonoid R] (f : Row → R) (t : Bool) (r : Row) :
    foldRows (fillerFn f) t r = f r := by cases r <;> simp [fillerFn,main]

@[simp] theorem canonical_mass (r : Row) (t : Bool) : foldRows mass t r = 3 := by
  cases r <;> simp [mass,main]

theorem Bag.eval_filler {R : Type*} [AddCommMonoid R] (B : Bag) (f : Row → R) :
    B.eval (fillerFn f) = (B.fills.map f).sum := by simp [Bag.eval,fillerFn]

theorem Bag.eval_mass (B : Bag) : B.eval mass = 3*(B.fills.count .dummy : ℤ) + B.mains.length := by
  have aux (rs : List Row) :
      (rs.map (fun r => mass (.filler r))).sum = 3*(rs.count .dummy : ℤ) := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      cases r <;> simp [mass]
      ring
  rw [Bag.eval,aux]
  simp [mass]

private theorem filler_mod (n : ℕ) (fs : List Row) :
    (fs.map (fun r => weight n (.filler r))).sum % 8 = (fs.count .dummy : ℤ) % 8 := by
  induction fs with
  | nil => simp
  | cons r rs ih =>
    cases r <;> simp [weight, W] at * <;> omega

theorem mass_lower (n : ℕ) (B : Bag) (hw : B.eval (weight n) = W n) : 3 ≤ B.eval mass := by
  rw [Bag.eval_mass]
  by_contra! h
  have hd : B.fills.count .dummy = 0 := by omega
  have hf := filler_mod n B.fills
  rw [hd] at hf
  obtain ⟨fs,ms⟩ := B
  simp only [Bag.eval] at hw
  change 3 * (fs.count .dummy : ℤ) + ms.length < 3 at h
  change (fs.map _).sum % 8 = (0:ℤ) % 8 at hf
  generalize hx : (fs.map (fun r => weight n (.filler r))).sum = F at hw hf
  match ms with
  | [] => simp [W] at hw; omega
  | [(k,u)] => cases u <;> simp [weight,offset,W] at hw <;> omega
  | [(k,u),(l,v)] => cases u <;> cases v <;> simp [weight,offset,W] at hw <;> omega
  | a::b::c::xs => simp at h; omega

private theorem collect_levels (xs : List Piece) (n : ℕ) (h : ∀ p ∈ xs, valid n p) :
    ∀ m ∈ (collect xs).mains, m.1 ≤ depth n := by
  induction xs with
  | nil => simp [collect]
  | cons p ps ih =>
    have hh := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p (List.mem_cons_self ..)
    cases p <;> simp [collect,valid] at * <;> grind

theorem bag_levels {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (j : Fin n) :
    ∀ m ∈ (bag hn A j).mains, m.1 ≤ depth n := by
  apply collect_levels
  simp only [List.mem_map]
  rintro _ ⟨e,_,rfl⟩
  exact tag_valid hn false e

theorem filler_lower (n : ℕ) (B : Bag) (hw : B.eval (weight n) = W n) (hm : B.eval mass = 3)
    (hlev : ∀ m ∈ B.mains, m.1 ≤ depth n) : 1 ≤ B.fills.length := by
  by_contra! h
  have hf : B.fills = [] := List.length_eq_zero_iff.mp (by omega)
  rw [Bag.eval_mass,hf] at hm
  simp at hm
  simp only [Bag.eval,hf,List.map_nil,List.sum_nil,zero_add] at hw
  have bound (ms : List (ℕ × Kind)) (hl : ∀ m ∈ ms, m.1 ≤ depth n) :
      (ms.map fun (k,v) => weight n (.main k v)).sum ≤ ms.length*(8*(depth n:ℤ)+5) := by
    induction ms with
    | nil => simp
    | cons p ps ih =>
      have h₁ := hl p (by simp)
      have h₂ := ih (fun q hq => hl q (by simp [hq]))
      rcases p with ⟨k,kind⟩
      cases kind <;> simp [weight,offset,add_mul] at * <;> omega
  have hh := bound _ hlev
  rw [hw,hm] at hh
  simp [W] at hh
  omega

theorem tight_sum {n} (f : Fin n → ℤ) (a : ℤ) (h : ∀ j, a ≤ f j)
    (ht : ∑ j, f j = ∑ _ : Fin n, a) : ∀ j, f j = a := by
  have hz : ∑ j, (f j-a) = 0 := by rw [Finset.sum_sub_distrib,ht,sub_self]
  intro j
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (h j))).mp hz j (by simp)
  omega

def equalBase {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) :=
  ∀ j, (bag hn A j).eval (weight n) = W n

theorem one_filler_three {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (hw : equalBase hn A) :
    ∀ j, (bag hn A j).fills.length = 1 ∧ (bag hn A j).eval mass = 3 := by
  have total := conservation hn A false mass rfl
  simp only [canonical_mass] at total
  have hm := tight_sum _ _ (fun j => mass_lower n _ (hw j)) total
  let f := fillerFn (fun _ => (1:ℤ))
  have hh (j) : (bag hn A j).eval f = ((bag hn A j).fills.length : ℤ) := by
    simp [f,Bag.eval_filler]
  have ht := conservation hn A false f rfl
  simp only [hh, f, fold_filler] at ht
  have hf := tight_sum _ _ (fun j => (show (1:ℤ) ≤ (bag hn A j).fills.length by
    exact_mod_cast filler_lower n _ (hw j) (hm j) (bag_levels hn A j))) ht
  exact fun j => ⟨by exact_mod_cast hf j, hm j⟩


#print axioms eval_collect
#print axioms bag_sum
#print axioms conservation
#print axioms fold_filler
#print axioms canonical_mass
#print axioms Bag.eval_filler
#print axioms Bag.eval_mass
#print axioms filler_mod
#print axioms mass_lower
#print axioms collect_levels
#print axioms bag_levels
#print axioms filler_lower
#print axioms tight_sum
#print axioms one_filler_three

end MMS.Large

/-! ## Equality in the sum-of-squares bound for the three item levels -/

namespace MMS.Large

def start : Row → ℕ | .bottom k | .mid k _ => k | _ => 0
def step : Row → ℕ | .mid .. => 1 | _ => 0
def levels (r : Row) : List ℕ :=
  if r = .dummy then [] else [start r, start r + step r, start r + step r]

def square (k : ℕ) := (k:ℤ)^2
def moment : Piece → ℤ
  | .main k _ => square k
  | .filler r => -((levels r).map square).sum
  | .pad => 0

@[simp] theorem canonical_moment (t : Bool) (r : Row) : foldRows moment t r = 0 := by
  cases r <;> simp [moment,levels,start,step,main]

def Fits (B : Bag) (r : Row) (fam : Bool) :=
  B.fills = [r] ∧ (B.mains.map Prod.fst).Perm (levels r) ∧
    ∀ m ∈ B.mains, family m.2 = fam

private theorem int_pair (z : ℤ) : 0 ≤ z*(z-1) := by
  rcases le_or_gt z 0 with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg h.le (by omega)

private theorem level_variance (r : Row) {u v w : ℕ} (hr : r ≠ .dummy)
    (hs : u+v+w = 3*start r + 2*step r) :
    0 ≤ square u + square v + square w - ((levels r).map square).sum ∧
    (square u + square v + square w - ((levels r).map square).sum = 0 →
      [u,v,w].Perm (levels r)) := by
  let k := start r
  let z := step r
  have hz : z = 0 ∨ z = 1 := by cases r <;> simp [z,step]
  change u+v+w = 3*k + 2*z at hs
  have H : (u:ℤ)+v+w = 3*k+2*z := by exact_mod_cast hs
  have d (a : ℕ) := int_pair ((a:ℤ)-k)
  have id : square u + square v + square w - ((levels r).map square).sum =
      ((u:ℤ)-k)*(u-k-1) + ((v:ℤ)-k)*(v-k-1) + ((w:ℤ)-k)*(w-k-1) := by
    simp only [levels,if_neg hr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change square u + square v + square w - (square k + (square (k+z) + square (k+z))) = _
    unfold square
    push_cast
    rcases hz with hz | hz <;> rw [hz] at H ⊢ <;> push_cast at H ⊢ <;> nlinarith [congrArg (· * (k:ℤ)) H]
  rw [id]
  refine ⟨by linarith [d u, d v, d w], ?_⟩
  intro h0
  have ex (a : ℕ) (ha : ((a:ℤ)-k)*(a-k-1) = 0) : a=k ∨ a=k+1 := by
    rcases mul_eq_zero.mp ha with h | h <;> omega
  have eu := ex u (by linarith [d v, d w, d u])
  have ev := ex v (by linarith [d v, d w, d u])
  have ew := ex w (by linarith [d v, d w, d u])
  simp only [levels,if_neg hr]
  change [u,v,w].Perm [k,k+z,k+z]
  rcases hz with hz | hz <;> rw [hz] at hs ⊢ <;>
    rcases eu with rfl | rfl <;> rcases ev with rfl | rfl <;> rcases ew with rfl | rfl <;>
    first | omega | simp | exact List.Perm.swap .. |
      exact (List.Perm.cons _ (List.Perm.swap ..)).trans (List.Perm.swap ..)

private theorem offsets {n u v w} (r : Row) (hr : r ≠ .dummy) (ka kb kc : Kind)
    (h : weight n (.filler r) + (weight n (.main u ka) + (weight n (.main v kb) +
      weight n (.main w kc))) = W n) :
    (family kb = family ka ∧ family kc = family ka) ∧ u+v+w = 3*start r + 2*step r := by
  cases r <;> cases ka <;> cases kb <;> cases kc <;>
    simp [family,weight,offset,start,step] at * <;> omega

theorem local_shape {n} (B : Bag) (hw : B.eval (weight n) = W n)
    (hf : B.fills.length = 1) (hm : B.eval mass = 3) :
    0 ≤ B.eval moment ∧ (B.eval moment = 0 → ∃ r f, Fits B r f) := by
  obtain ⟨fs,ms⟩ := B
  change fs.length = 1 at hf
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp hf
  rw [Bag.eval_mass] at hm
  by_cases hr : r = .dummy
  · subst r
    simp at hm
    subst ms
    simp [Bag.eval,moment,levels]
    exact ⟨.dummy,Or.inl ⟨rfl,List.Perm.nil,by simp⟩⟩
  · have hm' : ms.length = 3 := by simp [hr] at hm; omega
    obtain ⟨⟨u,ka⟩,ms,rfl,h₂⟩ := List.length_eq_succ_iff.mp hm'
    obtain ⟨⟨v,b⟩,ms,rfl,h₁⟩ := List.length_eq_succ_iff.mp h₂
    obtain ⟨⟨w,c⟩,rfl⟩ := List.length_eq_one_iff.mp h₁
    simp only [Bag.eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hw ⊢
    obtain ⟨⟨hb,hc⟩,hs⟩ := offsets r hr ka b c hw
    obtain ⟨hpos,heq⟩ := level_variance r hr hs
    simp only [moment]
    refine ⟨by linarith, fun hzero => ⟨r,family ka,rfl,heq (by linarith), ?_⟩⟩
    simp [hb,hc]

theorem shaped {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (hw : equalBase hn A) :
    ∀ j, ∃ r f, Fits (bag hn A j) r f := by
  have loc (j) := local_shape _ (hw j) (one_filler_three hn A hw j).1 (one_filler_three hn A hw j).2
  have tot := conservation hn A false moment rfl
  simp only [canonical_moment,Finset.sum_const_zero] at tot
  exact fun j => (loc j).2 ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (loc i).1)).mp tot j (by simp))


#print axioms canonical_moment
#print axioms int_pair
#print axioms level_variance
#print axioms offsets
#print axioms local_shape
#print axioms shaped

end MMS.Large

/-! ## Conservation of each family at each level -/

namespace MMS.Large

def role (t : Bool) : Row → Bool
  | .top => t
  | .bottom k | .mid k _ => remFamily t k
  | .dummy => false

def probe {R} [Zero R] (fr : Row → R) (fm : ℕ → Bool → R) : Piece → R
  | .filler r => fr r
  | .main k v => fm k (family v)
  | .pad => 0

def measure {R : Type*} [AddCommMonoid R] (fr : Row → R) (fm : ℕ → Bool → R)
    (r : Row) (s : Bool) := fr r + ((levels r).map (fun k => fm k s)).sum

theorem fits_eval {R : Type*} [AddCommMonoid R] {B r s} (h : Fits B r s)
    (fr : Row → R) (fm : ℕ → Bool → R) : B.eval (probe fr fm) = measure fr fm r s := by
  obtain ⟨hf,hl,hfams⟩ := h
  simp only [Bag.eval, hf, List.map_cons, List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    probe, measure]
  rw [← (hl.map (fun k => fm k s)).sum_eq,List.map_map]
  apply congrArg (fr r + ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  simp [hfams x hx]

@[simp] theorem probe_main {R} [Zero R] (fr : Row → R) (fm : ℕ → Bool → R) (k f j) :
    probe fr fm (main k f j) = fm k f := by cases f <;> by_cases h : j=2 <;> simp [probe,main,family,h]

theorem measure_canonical {R : Type*} [AddCommMonoid R] (fr : Row → R) (fm : ℕ → Bool → R) (t r) :
    foldRows (probe fr fm) t r = measure fr fm r (role t r) := by
  cases r <;> simp only [fold_top,fold_bottom,fold_mid,fold_dummy,probe_main] <;>
    simp [probe,measure,levels,start,step,role,add_assoc]

theorem row_transfer {n} {hn : 1026 ≤ n} {A : Allocation n (4*n)} {rs : Fin n → Row}
    (h : ∀ j, (bag hn A j).fills = [rs j]) (fr : Row → ℤ) :
    ∑ j, fr (rs j) = ∑ j, fr (rowAt hn j) := by
  simpa [Bag.eval_filler,h] using conservation hn A false (fillerFn fr) rfl

def topFlag (r : Row) : ℤ := if r=.top then 1 else 0

private theorem no_top (k : ℕ) (u : Tree) : ((branchRows k u).map topFlag).sum = 0 := by
  induction u generalizing k with
  | leaf => simp [branchRows,topFlag]
  | fork l r hl hr => simp [branchRows,hl,hr,topFlag]

theorem unique_top {n} {hn : 1026 ≤ n} {A : Allocation n (4*n)} {rs : Fin n → Row}
    (h : ∀ j, (bag hn A j).fills = [rs j]) : ∃! j, rs j = .top := by
  have ht := row_transfer h topFlag
  rw [sum_rows] at ht
  simp only [rows,List.map_cons,List.map_append,List.sum_cons,List.sum_append,no_top,
    List.map_replicate,List.sum_replicate] at ht
  simp [topFlag] at ht
  have hc : (Finset.univ.filter fun j => rs j = .top).card = 1 := by

    exact_mod_cast ht
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hc
  simpa [Finset.ext_iff] using (show ∃! j, j ∈ Finset.univ.filter (fun a => rs a = .top) by
    rw [hx]; exact ⟨x,by simp,by simp⟩)

def hits (k : ℕ) (r : Row) : ℤ := (levels r).count k

private theorem hit_measure (k : ℕ) (s : Bool) (r : Row) (f : Bool) :
    measure (fun _ => (0:ℤ)) (fun l a => if l=k ∧ a=s then 1 else 0) r f =
      if f=s then hits k r else 0 := by
  unfold measure hits
  generalize levels r = xs
  induction xs with
  | nil => simp
  | cons j js ih =>
    by_cases hj : j=k <;> by_cases hf : f=s <;> simp_all
    omega

private theorem role_count {n} {hn : 1026 ≤ n} {A : Allocation n (4*n)} {rs : Fin n → Row} {fs : Fin n → Bool}
    (h : ∀ j, Fits (bag hn A j) (rs j) (fs j)) (t s : Bool) (k : ℕ) :
    (∑ j, if fs j=s then hits k (rs j) else 0) =
    ∑ j, if role t (rs j)=s then hits k (rs j) else 0 := by
  let fr := fun _ : Row => (0:ℤ)
  let fm := fun (l : ℕ) (a : Bool) => if l=k ∧ a=s then (1:ℤ) else 0
  have ht := conservation hn A t (probe fr fm) rfl
  simp only [fun j => fits_eval (h j) fr fm,measure_canonical,fr,fm,hit_measure] at ht
  exact ht.trans (row_transfer (fun j => (h j).1) (fun r => if role t r=s then hits k r else 0)).symm

def outgoing (k : ℕ) (r : Row) : Prop := r = .bottom k ∨ ∃ a, r = .mid k a

private theorem incoming {k : ℕ} {t : Bool} {r : Row} (hh : hits k r ≠ 0)
    (hr : role t r = !(remFamily t k)) :
    (k=0 ∧ r=.top) ∨ ∃ p a, k=p+1 ∧ r=.mid p a := by
  have hm : k ∈ levels r := List.count_pos_iff.mp (show 0 < (levels r).count k by
    unfold hits at hh; omega)
  cases r with
  | dummy => simp [levels] at hm
  | top => simp [levels,start,step] at hm; exact Or.inl ⟨hm,rfl⟩
  | bottom l =>
    simp [levels,start,step] at hm
    subst k
    simp [role] at hr
  | mid p a =>
    simp [levels,start,step] at hm
    rcases hm with rfl | h
    · simp [role] at hr
    · exact Or.inr ⟨p,a,h,rfl⟩

/-- At each level all incoming slots use the same family. They exhaust that
family's stock at that level, forcing every outgoing slot into the other family. -/
theorem rigidity {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (hw : equalBase hn A) :
    ∃ (t : Bool) (rs : Fin n → Row), ∀ j, Fits (bag hn A j) (rs j) (role t (rs j)) := by
  classical
  choose rs fs h using shaped hn A hw
  obtain ⟨z,hz,huniq⟩ := unique_top (fun j => (h j).1)
  let t := fs z
  have htop (i) (hi : rs i = .top) : fs i=t := congrArg fs (huniq i hi)
  have out (k : ℕ) : ∀ i, outgoing k (rs i) → fs i = remFamily t k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      let s := !(remFamily t k)
      have hin (j) (hj : role t (rs j)=s) (hh : hits k (rs j) ≠ 0) : fs j=s := by
        obtain ⟨rfl,ht⟩ | ⟨p,a,rfl,hm⟩ := incoming hh hj
        · simpa [s,remFamily] using htop j ht
        · simpa [s,remFamily] using ih p (by omega) j (Or.inr ⟨a,hm⟩)
      let f := fun j => if fs j=s then hits k (rs j) else 0
      let g := fun j => if role t (rs j)=s then hits k (rs j) else 0
      have le (j) : g j ≤ f j := by
        have pos : 0 ≤ hits k (rs j) := Int.natCast_nonneg _
        by_cases hh : hits k (rs j)=0
        · simp [f,g,hh]
        · by_cases hj : role t (rs j)=s
          · simp [f,g,hj,hin j hj hh]
          · simp [f,g,hj]; split <;> omega
      have eqsum : ∑ j, (f j-g j) = 0 := by rw [Finset.sum_sub_distrib,show ∑ j, f j = ∑ j, g j from role_count h t s k,sub_self]
      have eqj (j) := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (le j))).mp eqsum j (by simp)
      intro i hi
      have hh := eqj i
      obtain hr | ⟨a,hr⟩ := hi <;> simp [f,g,hr,role,s,hits,levels,start,step] at hh <;>
        cases he : remFamily t k <;> cases hf : fs i <;> simp_all
  refine ⟨t,rs,fun j => ?_⟩
  cases hr : rs j with
  | top => simpa only [hr,role,htop j hr] using h j
  | mid k a =>
    have he := out k j (Or.inr ⟨a,hr⟩)
    simpa [hr,he,role] using h j
  | bottom k =>
    have he := out k j (Or.inl hr)
    simpa [hr,he,role] using h j
  | dummy =>
    obtain ⟨hf,hl,_⟩ := h j
    rw [hr] at hf hl
    have hnil : (bag hn A j).mains = [] := by simpa [levels] using hl
    exact ⟨hf,hl,by simp [hnil]⟩


#print axioms fits_eval
#print axioms probe_main
#print axioms measure_canonical
#print axioms row_transfer
#print axioms no_top
#print axioms unique_top
#print axioms hit_measure
#print axioms role_count
#print axioms incoming
#print axioms rigidity

end MMS.Large

/-! ## Classification up to bundle order, identical copies and padding -/

namespace MMS.Large

/-- Identical intermediate fillers have three construction indices. Physical
item classes forget that index. Padding can be distributed arbitrarily. -/
def classTest (f : Piece → ℤ) := f .pad = 0 ∧ ∀ k a b, f (.filler (.mid k a)) = f (.filler (.mid k b))

def sameRow (B : Bag) (t : Bool) (r : Row) :=
  ∀ f : Piece → ℤ, classTest f → B.eval f = foldRows f t r

def reindex (r : Row) (bigFirst : Bool) : Row :=
  match r with
  | .mid k _ => .mid k (if bigFirst then 2 else 0)
  | _ => r

def key (t : Bool) : Row → Row
  | .mid k a => reindex (.mid k a) (remFamily t k && decide (a=2))
  | r => r

private theorem pull_perm {α β : Type*} [DecidableEq α] (u : α → β) {xs : List α} {ys : List β}
    (h : (xs.map u).Perm ys) : ∃ zs, xs.Perm zs ∧ zs.map u = ys := by
  induction ys generalizing xs with
  | nil =>
    have hm := h.eq_nil
    exact ⟨[],by simp_all, rfl⟩
  | cons y ys ih =>
    obtain ⟨x,hx,he⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
    have pp := List.perm_cons_erase hx
    have pm := (pp.map u).symm.trans h
    simp only [List.map_cons,he] at pm
    obtain ⟨zs,hz,hm⟩ := ih pm.cons_inv
    exact ⟨x::zs,pp.trans (hz.cons x),by simp [he,hm]⟩

private theorem sorted_three {xs : List (ℕ × Kind)} {k l : ℕ}
    (h : (xs.map Prod.fst).Perm [k,l,l]) :
    ∃ u v w : Kind, xs.Perm [(k,u),(l,v),(l,w)] := by
  obtain ⟨zs,hs,hm⟩ := pull_perm Prod.fst h
  obtain ⟨⟨x,u⟩,ts,hs₁,hx,h₁⟩ := List.map_eq_cons_iff.mp hm
  obtain ⟨⟨y,v⟩,us,hs₂,hy,h₂⟩ := List.map_eq_cons_iff.mp h₁
  obtain ⟨⟨z,w⟩,vs,hs₃,hz,h₃⟩ := List.map_eq_cons_iff.mp h₂
  change x=k at hx
  change y=l at hy
  change z=l at hz
  rw [hs₁,hs₂,hs₃,List.map_eq_nil_iff.mp h₃,hx,hy,hz] at hs
  exact ⟨u,v,w,hs⟩

private theorem eval_three (B : Bag) {r u v w} (hf : B.fills = [r])
    (hp : B.mains.Perm [(start r,u),(start r+step r,v),(start r+step r,w)]) (f : Piece → ℤ) :
    B.eval f = f (.filler r) + (f (.main (start r) u) +
    (f (.main (start r+step r) v) + f (.main (start r+step r) w))) := by
  unfold Bag.eval
  rw [hf,(hp.map (fun p => f (.main p.1 p.2))).sum_eq]
  simp

def payload (f : Piece → ℤ) (s b : Bool) (k l : ℕ) :=
  if s then
    if b then f (.main k .big) + (f (.main l .s) + f (.main l .s))
    else f (.main k .s) + (f (.main l .s) + f (.main l .big))
  else f (.main k .a) + (f (.main l .a) + f (.main l .a))

private theorem three_letters (f : Piece → ℤ) (k l : ℕ) (u v w : Kind)
    (h : offset u + offset v + offset w = 9) :
    f (.main k u) + (f (.main l v) + f (.main l w)) = payload f (family u) (decide (u=.big)) k l := by
  cases u <;> cases v <;> cases w <;> simp [offset,family,payload] at *
  omega

private theorem sorted_offsets {n} {r : Row} (hr : r ≠ .dummy) (u v w : Kind)
    (h : weight n (.filler r) + (weight n (.main (start r) u) +
    (weight n (.main (start r+step r) v) + weight n (.main (start r+step r) w))) = W n) :
    offset u + offset v + offset w = 9 := by
  cases r <;> simp [start,step,weight] at * <;> omega

private theorem payload_row (f : Piece → ℤ) (hc : classTest f) (t : Bool) (r : Row) (hr : r ≠ .dummy)
    (b : Bool) :
    foldRows f t (reindex r b) = f (.filler r) + payload f (role t r) b (start r) (start r+step r) := by
  cases r with
  | dummy => contradiction
  | top => cases t <;> cases b <;> simp (config := {decide:=true}) [reindex,start,step,payload,main] <;> omega
  | bottom k =>
    cases h : remFamily t k <;> cases b <;>
      simp (config := {decide:=true}) [reindex,role,start,step,payload,h,main] <;> omega
  | mid k a =>
    cases h : remFamily t k <;> cases b <;>
      simp (config := {decide:=true}) [reindex,role,start,step,payload,h,main,hc.2 k _ a] <;> omega

theorem local_key {n B r t} (h : Fits B r (role t r)) (hw : B.eval (weight n) = W n) :
    ∃ q, key t q=q ∧ sameRow B t q := by
  obtain ⟨hf,hl,hfams⟩ := h
  by_cases hd : r=.dummy
  · subst r
    have hm : B.mains=[] := by simpa [levels] using hl
    exact ⟨.dummy,rfl,fun f hc => by simp [Bag.eval,hf,hm,hc.1]⟩
  · simp only [levels,if_neg hd] at hl
    obtain ⟨u,v,w,hp⟩ := sorted_three hl
    have hoff := sorted_offsets hd u v w ((eval_three B hf hp _).symm.trans hw)
    have hu := hfams _ (hp.mem_iff.mpr (List.mem_cons_self ..))
    change family u = role t r at hu
    refine ⟨reindex r (decide (u=.big)),?_,?_⟩
    · cases r with
      | mid k a =>
        cases u <;> simp_all (config := {decide:=true}) [role,key,reindex,family]
      | _ => rfl
    · intro f hc
      rw [eval_three B hf hp,three_letters _ _ _ _ _ _ hoff,hu,payload_row f hc t r hd]

/-- The coefficient of an outgoing large letter records which intermediate
row takes it as anchor. Children at that level use the opposite family. -/
def liftTest (t : Bool) (F : Row → ℤ) : Piece → ℤ
  | .pad => 0
  | .main k .big => if remFamily t k then F (.mid k 2) - F (.mid k 0) else 0
  | .main _ _ => 0
  | .filler (.mid k _) => F (.mid k 0)
  | .filler (.bottom k) => F (.bottom k) - (if remFamily t k then F (.mid k 2)-F (.mid k 0) else 0)
  | .filler r => F r

theorem lift_key (t : Bool) (F : Row → ℤ) (r : Row) : foldRows (liftTest t F) t r = F (key t r) := by
  cases r with
  | top => cases t <;> simp (config := {decide:=true}) [key,main,liftTest]
  | dummy => simp [key,liftTest]
  | bottom k =>
    cases h : remFamily t k <;> simp (config := {decide:=true}) [key,main,liftTest,h]
  | mid k a =>
    by_cases ha : a=2 <;> cases h : remFamily t k <;>
      simp (config := {decide:=true}) [key,reindex,main,liftTest,remFamily,h,ha]

theorem canonical_key (t : Bool) (r : Row) (f : Piece → ℤ) (hc : classTest f) :
    foldRows f t (key t r) = foldRows f t r := by
  cases r with
  | mid k a =>
    by_cases ha : a=2 <;> cases h : remFamily t k <;>
      simp (config := {decide:=true}) [key,reindex,h,main,ha,hc.2 k _ a]
  | _ => rfl

/-- Full uniqueness up to bundle order, indistinguishable copies and padding.
Class indicators are among the integer tests, so these equalities identify all
multiplicities in each bundle. -/
theorem base_partitions {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (hw : equalBase hn A) :
    ∃ (t : Bool) (σ : Equiv.Perm (Fin n)), ∀ j f, classTest f →
      (bag hn A j).eval f = (bag hn (partition hn t) (σ j)).eval f := by
  obtain ⟨t,rs,h⟩ := rigidity hn A hw
  choose q hkey hq using fun j => local_key (h j) (hw j)
  have ht (F : Row → ℤ) : ∑ j, F (q j) = ∑ j, F (key t (rowAt hn j)) := by
    have hc : classTest (liftTest t F) := ⟨rfl,fun _ _ _ => rfl⟩
    have he := conservation hn A t (liftTest t F) rfl
    simpa only [fun j => hq j _ hc,lift_key,hkey] using he
  have hcard (r : Row) : Fintype.card {j // q j = r} =
      Fintype.card {j // key t (rowAt hn j) = r} := by
    simp only [Fintype.card_subtype,Finset.card_filter]
    exact_mod_cast ht (fun x => if x = r then (1:ℤ) else 0)
  let E := fun r => Fintype.equivOfCardEq (hcard r)
  refine ⟨t,Equiv.ofFiberEquiv E,fun j f hc => ?_⟩
  rw [hq j f hc,bag_sum _ _ _ _ hc.1,partition_sum,← Equiv.ofFiberEquiv_map E j,canonical_key _ _ _ hc]


#print axioms pull_perm
#print axioms sorted_three
#print axioms eval_three
#print axioms three_letters
#print axioms sorted_offsets
#print axioms payload_row
#print axioms local_key
#print axioms lift_key
#print axioms canonical_key
#print axioms base_partitions

end MMS.Large

/-! ## The three extra threshold bundles -/

namespace MMS.Large

def parity (k : ℕ) : ℤ := (-1)^k
theorem parity_cases (k : ℕ) : parity k = 1 ∨ parity k = -1 := neg_one_pow_eq_or ℤ k
theorem parity_next (k : ℕ) : parity (k+1) = -parity k := by simp [parity,pow_succ]

def bad : Row → ℤ
  | .top => 1
  | .bottom k => if parity k = -1 then 1 else 0
  | .mid k _ => if k=0 ∨ parity k = -1 then 1 else 0
  | .dummy => 0

theorem bad_bit (r : Row) : bad r = 0 ∨ bad r = 1 := by cases r <;> simp [bad] <;> tauto

private theorem alt_cast (k : ℕ) : alt k = (parity k:ℝ)/3 := by simp [alt,parity]

theorem threshold {n} (hn : 1026 ≤ n) (r : Row) (hr : legal (depth n) r) :
    bad r = 1 ↔ gap n ≤ difference x r := by
  obtain ⟨he,he'⟩ := eps_bounds hn
  cases r with
  | dummy => simp [difference,bad,gap]; linarith
  | top => norm_num [bad,difference,x,alt,gap]; linarith
  | mid k a =>
    by_cases hk : k=0
    · subst k
      norm_num [bad,difference,x,alt,gap]; linarith
    · have hh : 2 / (2:ℝ)^(k+1) = (2/2^k)/2 := by rw [pow_succ,div_mul_eq_div_div]
      simp only [bad,hk,false_or,difference,x,alt_succ,if_neg (Nat.succ_ne_zero k),hh,alt_cast,gap]
      rcases parity_cases k with h | h <;> rw [h] <;> norm_num <;> linarith
  | bottom k =>
    obtain ⟨_,hk⟩ := hr
    have h0 : k ≠ 0 := by have := (size_bounds hn).2.2.1; omega
    have hb := pert_bottom (k:=k) hk
    have hp : 0 < 2/(2:ℝ)^k := by positivity
    simp only [bad,difference,x,alt_cast,if_neg h0,gap]
    rcases parity_cases k with h | h <;> rw [h] <;> norm_num <;> linarith

def bonus (k : ℕ) : Tree → ℤ | .leaf => 0 | .fork .. => if k=0 then 6 else 0

private theorem branch_bad (k : ℕ) (u : Tree) :
    2*((branchRows k u).map bad).sum =
      ((branchRows k u).length : ℤ) - parity k + bonus k u := by
  induction u generalizing k with
  | leaf =>
    rcases parity_cases k with h | h <;> simp [branchRows,bad,h,bonus]
  | fork l r hl hr =>
    have h1 := hl (k+1)
    have h2 := hr (k+1)
    have nz (v : Tree) : bonus (k+1) v = 0 := by cases v <;> simp [bonus]
    rw [nz,parity_next] at h1 h2
    simp only [branchRows,List.length_append,List.length_cons,List.length_nil,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bad,bonus,Nat.cast_add]
    by_cases hk : k=0
    · subst k
      norm_num [parity] at *; omega
    · rcases parity_cases k with h | h <;> simp [h,hk] at * <;> omega

theorem bad_count {n} (hn : 1026 ≤ n) : ∑ j, bad (rowAt hn j) = 2*b n + (2:ℤ) := by
  have hb := branch_bad 0 (familyTree n)
  have hd := (size_bounds hn).2.2.1
  have hd' : ∃ d, depth n-1=d+1 := ⟨depth n-2,by omega⟩
  obtain ⟨d,he⟩ := hd'
  have hb' : bonus 0 (familyTree n) = 6 := by simp [familyTree,he,tree,bonus]
  rw [hb'] at hb
  have hh := rows_length hn
  simp only [rows,List.length_cons,List.length_append,List.length_replicate] at hh
  rw [sum_rows]
  simp [rows,bad,List.map_append, List.sum_append] at *
  simp [parity] at hb
  unfold b delta at *
  omega


#print axioms parity_cases
#print axioms parity_next
#print axioms bad_bit
#print axioms alt_cast
#print axioms threshold
#print axioms branch_bad
#print axioms bad_count

end MMS.Large

/-! ## Base imbalance and the wrong-type recipient -/

namespace MMS.Large

theorem population {n} (t : Bool) :
    (Finset.univ.filter fun i : Fin n => typeOf i = t).card ≤ (n+1)/2 := by
  let f (j : {i : Fin n // typeOf i = t}) : Fin ((n+1)/2) :=
    ⟨if t then j.val.val - n/2 else j.val.val, by
      have h := j.property
      have h' := j.val.isLt
      cases t <;> simp [typeOf] at h ⊢ <;> omega⟩
  have hf : Function.Injective f := by
    intro a b e
    apply Subtype.ext
    apply Fin.ext
    have ha := a.property
    have hb := b.property
    have hh := congrArg Fin.val e
    cases t <;> simp [f,typeOf] at * <;> omega
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective f hf

theorem conflicting_recipient {n} {hn : 1026 ≤ n} {A : Allocation n (4*n)} {rs : Fin n → Row}
    (h : ∀ j, (bag hn A j).fills = [rs j]) (t : Bool) :
    ∃ j, typeOf j = !t ∧ bad (rs j) = 1 := by
  have ht := (row_transfer h bad).trans (bad_count hn)
  by_contra! hn'
  have hle (j) : bad (rs j) ≤ if typeOf j=t then (1:ℤ) else 0 := by
    rcases bad_bit (rs j) with hz | hz <;> rw [hz] <;> split <;> try norm_num
    rename_i hh
    have he : typeOf j = !t := by cases t <;> cases h' : typeOf j <;> simp_all
    exact False.elim (hn' j he hz)
  have hu := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hle j)
  rw [ht] at hu
  have hp := population (n:=n) t
  rw [Finset.card_filter] at hp
  have hp' : (∑ j : Fin n, if typeOf j=t then (1:ℤ) else 0) ≤ ((n+1)/2 : ℕ) := by exact_mod_cast hp
  have hb : n ≤ 4*b n+1 := by unfold b; omega
  omega

private theorem shape_legal {n} {hn : 1026 ≤ n} {A : Allocation n (4*n)} {rs : Fin n → Row}
    (h : ∀ j, (bag hn A j).fills = [rs j]) (i : Fin n) : legal (depth n) (rs i) := by
  classical
  let f (r : Row) : ℤ := if r ∈ rows n then 0 else 1
  have ht := row_transfer h f
  have h0 (j) : f (rowAt hn j) = 0 := if_pos (rowAt_mem hn j)
  simp only [h0,Finset.sum_const_zero] at ht
  have h₁ (j : Fin n) : 0 ≤ f (rs j) := by unfold f; split <;> norm_num
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h₁ j)).mp ht i (by simp)
  apply legal_rows
  by_contra hh
  simp [f,hh] at this

theorem deficit_transfer {n r B t} (h : Fits B r (role t r)) (s : Bool) :
    B.eval (deficit n s) = foldRows (deficit n s) t r := by
  let fr := fun r => T n - ownerMain r
  let fm := fun k f => if f=remFamily s k then max (x k) 0 else max (-x k) 0
  have eqn : deficit n s = probe fr fm := by funext p; cases p <;> rfl
  rw [eqn, fits_eval h,measure_canonical]

theorem assigned {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) (j : Fin n) :
    bundleValue (goods hn) j A j = 2*(((bag hn A j).eval (weight n) : ℤ) : ℝ) -
      (bag hn A j).eval (deficit n (typeOf j)) ∧
    bundleValue (chores hn) j A j = 2*(((bag hn A j).eval (weight n) : ℤ) : ℝ) +
      (bag hn A j).eval (deficit n (typeOf j)) := by
  simp only [bundleValue,goods,chores,Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum,bag_sum hn A j _ (show weight n .pad = 0 from rfl),
    bag_sum hn A j _ (show deficit n (typeOf j) .pad = 0 from rfl),Int.cast_sum, and_self]

theorem integer_imbalance {n} {f : Fin n → ℤ} {a : ℤ}
    (h : ∑ j, f j = ∑ _ : Fin n, a) (hn : ¬ ∀ j, f j=a) :
    (∃ j, f j ≤ a-1) ∧ (∃ j, a+1 ≤ f j) := by
  constructor
  · by_contra! h'
    exact hn (tight_sum _ _ (fun j => by have := h' j; omega) h)
  · by_contra! h'
    have ht : ∑ j, -f j = ∑ _ : Fin n, -a := by simp only [Finset.sum_neg_distrib,h]
    have hh := tight_sum _ _ (fun j => (show -a ≤ -f j by have := h' j; omega)) ht
    exact hn (fun j => by have := hh j; omega)

/-- Absolute losses before normalizing by the individual shares. -/
theorem obstruction {n} (hn : 1026 ≤ n) (A : Allocation n (4*n)) :
    (∃ j, bundleValue (goods hn) j A j ≤ 2*(W n:ℝ)-T n-gap n) ∧
    (∃ j, 2*(W n:ℝ)+T n+gap n ≤ bundleValue (chores hn) j A j) := by
  by_cases he : equalBase hn A
  · obtain ⟨t,rs,h⟩ := rigidity hn A he
    obtain ⟨j,hj,hb⟩ := conflicting_recipient (fun i => (h i).1) t
    have hd := (deficit_transfer (n:=n) (h j) (!t)).trans (canonical_deficit n t (rs j)).2
    have hh := (threshold hn _ (shape_legal (fun i => (h i).1) j)).mp hb
    have ha := assigned hn A j
    rw [hj,he j,hd,Int.cast_natCast] at ha
    exact ⟨⟨j,by linarith [ha.1]⟩,⟨j,by linarith [ha.2]⟩⟩
  · have ht := conservation hn A false (weight n) rfl
    simp only [canonical_weight] at ht
    obtain ⟨⟨j,hj⟩,⟨i,hi⟩⟩ := integer_imbalance ht he
    have d (k) : 0 ≤ (bag hn A k).eval (deficit n (typeOf k)) := by
      rw [bag_sum hn A k _ rfl]
      exact Finset.sum_nonneg fun e _ => (deficit_bounds hn _ e).1
    have hj' : (((bag hn A j).eval (weight n) : ℤ) : ℝ) ≤ (W n:ℝ)-1 := by exact_mod_cast hj
    have hi' : (W n:ℝ)+1 ≤ (((bag hn A i).eval (weight n) : ℤ) : ℝ) := by exact_mod_cast hi
    refine ⟨⟨j,?_⟩,⟨i,?_⟩⟩
    · rw [(assigned hn A j).1]
      unfold T gap
      linarith [d j]
    · rw [(assigned hn A i).2]
      unfold T gap
      linarith [d i]


#print axioms population
#print axioms conflicting_recipient
#print axioms shape_legal
#print axioms deficit_transfer
#print axioms assigned
#print axioms integer_imbalance
#print axioms obstruction

end MMS.Large

/-! ## Scalar logarithmic bounds and comparison limits -/
namespace MMS.Scalar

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
#print axioms epsilon_budget
#print axioms level_bounds
#print axioms binary_log_bounds
#print axioms improves_old_gaps
#print axioms gap_ratio_limit
#print axioms asymptotic_factors
#print axioms five_agent_comparisons

end MMS.Scalar

/-! ## End-to-end guarantees and optimal simultaneous ratios -/

namespace MMS.Large

theorem share_positive {n} (hn : 1026 ≤ n) :
    0 < 2*(W n:ℝ)-T n ∧ 0 < 2*(W n:ℝ)+T n := by
  obtain ⟨h₀,h₁⟩ := eps_bounds hn
  simp only [W,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,T]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (depth n)]

/-- The strict inequality comes from n > 2^(depth+1), even if one keeps
only the weak scalar estimate at that depth. -/
theorem normalized_gap {n : ℕ} (hn : 1026 ≤ n) :
    1/(48*Real.logb 2 n) < gap n / (2*(W n:ℝ)-T n) ∧
    1/(48*Real.logb 2 n) < gap n / (2*(W n:ℝ)+T n) := by
  let d := depth n
  obtain ⟨_,_,hd,hs⟩ := size_bounds hn
  have hp : (2:ℝ)^(d+1) < n := by exact_mod_cast hs
  have hl := Real.logb_lt_logb (by norm_num : (1:ℝ)<2) (by positivity : 0<(2:ℝ)^(d+1)) hp
  simp [Real.logb_pow, Real.logb_self_eq_one] at hl
  have strict := one_div_lt_one_div_of_lt (by positivity : 0 < 48*((d:ℝ)+1))
    (show 48*((d:ℝ)+1) < 48*Real.logb 2 n by linarith)
  obtain ⟨hc,hg⟩ := MMS.Scalar.level_bounds d hd (d+1) le_rfl
  have gd : 2*(W n:ℝ)-T n = 48*d+33-MMS.Scalar.epsilon d := by
    simp [W,T,eps,MMS.Scalar.epsilon,d]; ring
  have cd : 2*(W n:ℝ)+T n = 48*d+35+MMS.Scalar.epsilon d := by
    simp [W,T,eps,MMS.Scalar.epsilon,d]; ring
  rw [gd,cd]
  exact ⟨strict.trans_le (hc.trans hg),strict.trans_le hc⟩

theorem large_goods {n : ℕ} (hn : 1026 ≤ n) :
    ¬ ∃ A : Allocation n (4*n), isGoodsAlphaMMS (goods hn) (1-1/(48*Real.logb 2 n)) A := by
  rintro ⟨A,h⟩
  obtain ⟨j,hj⟩ := (obstruction hn A).1
  have ha := h j
  rw [(shares hn j).1] at ha
  have hg := (lt_div_iff₀ (share_positive hn).1).mp (normalized_gap hn).1
  linarith

theorem large_chores {n : ℕ} (hn : 1026 ≤ n) :
    ¬ ∃ A : Allocation n (4*n), isChoresAlphaMMS (chores hn) (1+1/(48*Real.logb 2 n)) A := by
  rintro ⟨A,h⟩
  obtain ⟨j,hj⟩ := (obstruction hn A).2
  have ha := h j
  rw [(shares hn j).2] at ha
  have hg := (lt_div_iff₀ (share_positive hn).2).mp (normalized_gap hn).2
  linarith


#print axioms share_positive
#print axioms normalized_gap
#print axioms large_goods
#print axioms large_chores

end MMS.Large

namespace MMS

noncomputable def goodsRatio {n m} (v : Valuation n m) : ℝ :=
  ⨆ A : Allocation n m, ⨅ i : Fin n, bundleValue v i A i / goodsMMS v i
noncomputable def choresRatio {n m} (v : Valuation n m) : ℝ :=
  ⨅ A : Allocation n m, ⨆ i : Fin n, bundleValue v i A i / choresMMS v i

theorem ratio_le_of_goods_loss {n m} [NeZero n] (v : Valuation n m) (a : ℝ)
    (h : ∀ A : Allocation n m, ∃ i, bundleValue v i A i / goodsMMS v i ≤ a) :
    goodsRatio v ≤ a := by
  apply ciSup_le
  intro A
  obtain ⟨i,hi⟩ := h A
  exact (ciInf_le (Finite.bddBelow_range _) i).trans hi

theorem le_ratio_of_chores_loss {n m} [NeZero n] (v : Valuation n m) (a : ℝ)
    (h : ∀ A : Allocation n m, ∃ i, a ≤ bundleValue v i A i / choresMMS v i) :
    a ≤ choresRatio v := by
  apply le_ciInf
  intro A
  obtain ⟨i,hi⟩ := h A
  exact hi.trans (le_ciSup (f := fun j => bundleValue v j A j / choresMMS v j) (Finite.bddAbove_range _) i)

theorem large_ratios {n : ℕ} (hn : 1026 ≤ n) :
    goodsRatio (Large.goods hn) ≤ 1 - 1/(48*Real.logb 2 n) ∧
    1 + 1/(48*Real.logb 2 n) ≤ choresRatio (Large.chores hn) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · apply ratio_le_of_goods_loss
    intro A
    obtain ⟨i,hi⟩ := (Large.obstruction hn A).1
    refine ⟨i,?_⟩
    rw [(Large.shares hn i).1,div_le_iff₀ (Large.share_positive hn).1]
    have := (lt_div_iff₀ (Large.share_positive hn).1).mp (Large.normalized_gap hn).1
    linarith
  · apply le_ratio_of_chores_loss
    intro A
    obtain ⟨i,hi⟩ := (Large.obstruction hn A).2
    refine ⟨i,?_⟩
    rw [(Large.shares hn i).2,le_div_iff₀ (Large.share_positive hn).2]
    have := (lt_div_iff₀ (Large.share_positive hn).2).mp (Large.normalized_gap hn).2
    linarith

theorem five_ratios : goodsRatio Five.goods = 67/68 ∧ choresRatio Five.chores = 74/73 := by
  constructor
  · apply le_antisymm
    · apply ratio_le_of_goods_loss
      intro A
      obtain ⟨i,hi⟩ := Five.goods_obstruction A
      refine ⟨i,?_⟩
      rw [Five.goods_share,Five.score_cast,div_le_iff₀ (by norm_num)]
      norm_num
      exact_mod_cast hi
    · unfold goodsRatio
      refine le_trans (b := ⨅ i, bundleValue Five.goods i Five.goodsWitness i / goodsMMS Five.goods i)
        (le_ciInf fun i => ?_) (le_ciSup (f := fun A => ⨅ i, bundleValue Five.goods i A i / goodsMMS Five.goods i) (Finite.bddAbove_range _) Five.goodsWitness)
      exact (le_div_iff₀ (by rw [Five.goods_share]; norm_num)).2 (Five.achieves_goods i)
  · apply le_antisymm
    · unfold choresRatio
      refine le_trans (b := ⨆ i, bundleValue Five.chores i Five.choresWitness i / choresMMS Five.chores i)
        (ciInf_le (Finite.bddBelow_range _) Five.choresWitness) (ciSup_le fun i => ?_)
      exact (div_le_iff₀ (by rw [Five.chores_share]; norm_num)).2 (Five.achieves_chores i)
    · apply le_ratio_of_chores_loss
      intro A
      obtain ⟨i,hi⟩ := Five.chores_obstruction A
      refine ⟨i,?_⟩
      rw [Five.chores_share,Five.score_cast,le_div_iff₀ (by norm_num)]
      norm_num
      exact_mod_cast hi


#print axioms ratio_le_of_goods_loss
#print axioms le_ratio_of_chores_loss
#print axioms large_ratios
#print axioms five_ratios

end MMS

/-! ## The ceiling for balanced counting certificates -/

namespace MMS.Large

open Filter
open scoped Topology

noncomputable def bundleDef {n} (D : Bool → Fin (4*n) → ℝ) (t : Bool) (A : Allocation n (4*n)) (j : Fin n) :=
  ∑ e ∈ bundle A j, D t e

/-- A counting certificate on the no-dummy subsequence. The strict cardinal
inequality is the pigeonhole test against the balanced owner population. -/
structure CountingCertificate {n : ℕ} (hn : 1026 ≤ n) (Q τ g : ℝ) where
  noDummies : delta n = 0
  positiveGap : 0 < g
  imbalance : g ≤ Q-τ
  D : Bool → Fin (4*n) → ℝ
  nonnegative : ∀ t e, 0 ≤ D t e
  uniform : ∀ t j, bundleDef D t (partition hn t) j = τ
  count : ∀ t, n/2 < (Finset.univ.filter (fun j => τ+g ≤ bundleDef D (!t) (partition hn t) j)).card

theorem counting_ceiling {n : ℕ} {hn : 1026 ≤ n} {Q τ g : ℝ} (C : CountingCertificate hn Q τ g) :
    2 + 4/((n:ℝ)-2) ≤ Q/g := by
  let S := Finset.univ.filter (fun j => τ+g ≤ bundleDef C.D true (partition hn false) j)
  have tau : 0 ≤ τ := by
    rw [← C.uniform false (⟨0,by omega⟩ : Fin n)]
    exact Finset.sum_nonneg fun e _ => C.nonnegative _ e
  have hg := C.positiveGap
  have card : (n/2+1 : ℕ) ≤ S.card := C.count false
  have hsum := S.card_nsmul_le_sum (bundleDef C.D true (partition hn false)) (τ+g)
    (fun j hj => (Finset.mem_filter.mp hj).2)
  have sub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
    (f:=bundleDef C.D true (partition hn false))
    (fun j _ _ => Finset.sum_nonneg fun e _ => C.nonnegative _ e)
  have tot : ∑ j, bundleDef C.D true (partition hn false) j = n*τ := calc
    _ = ∑ e, C.D true e := sum_bundles _ _
    _ = ∑ j, bundleDef C.D true (partition hn true) j := (sum_bundles _ _).symm
    _ = _ := by simp [C.uniform]
  rw [tot] at sub
  rw [nsmul_eq_mul] at hsum
  have cc : ((n/2:ℕ):ℝ)+1 ≤ S.card := by exact_mod_cast card
  have bound := (mul_le_mul_of_nonneg_right cc (by linarith : 0 ≤ τ+g)).trans (hsum.trans sub)
  have nd := C.noDummies
  unfold delta at nd
  have hn' : (2:ℝ)*((n/2:ℕ):ℝ) = n := by exact_mod_cast (show 2*(n/2) = n by omega)
  have hp : 0 < (n:ℝ)-2 := by
    have : (1026:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hτ : ((n:ℝ)-2)*τ ≥ ((n:ℝ)+2)*g := by
    nlinarith [congrArg (· * τ) hn',congrArg (· * g) hn']
  have hq := mul_nonneg hp.le (sub_nonneg.mpr C.imbalance)
  apply (le_div_iff₀ hg).2
  rw [add_mul,div_mul_eq_mul_div]
  have h4 : 4*g/((n:ℝ)-2) ≤ Q-2*g := (div_le_iff₀ hp).2 (by nlinarith)
  linarith

noncomputable def envelope (d : ℕ) : ℝ := ((d:ℝ)+2)/(48*d+33)

theorem envelope_limit : Tendsto envelope atTop (𝓝 (1/48)) := by
  have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)
  have h := (tendsto_const_nhds (x:=(1:ℝ)) |>.add (hi.const_mul 2)).div
    (tendsto_const_nhds (x:=(48:ℝ)) |>.add (hi.const_mul 33)) (by norm_num)
  norm_num at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hn : (d:ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  dsimp [envelope]
  field_simp

theorem depth_tendsto : Tendsto depth atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨4*(2^k+1),fun n hn => ?_⟩
  have hb : 2^k ≤ b n-1 := by unfold b; omega
  have hp : 0 < 2^k := by positivity
  have := (Nat.le_log2 (by omega : b n-1 ≠ 0)).2 hb
  unfold depth; omega

noncomputable def certified (choresSign : Bool) (n : ℕ) (Q τ g : ℝ) :=
  g / (if choresSign then Q * W n + τ else Q * W n - τ) * Real.logb 2 n

theorem ceiling_envelope {n : ℕ} {hn : 1026 ≤ n} {Q τ g : ℝ} (C : CountingCertificate hn Q τ g)
    (s : Bool) : 0 ≤ certified s n Q τ g ∧ certified s n Q τ g ≤ envelope (depth n) := by
  have hg := C.positiveGap
  have hW : (1:ℝ) ≤ W n := by simp [W]; linarith [Nat.cast_nonneg (α:=ℝ) (depth n)]
  have hN : (1026:ℝ) ≤ n := by exact_mod_cast hn
  have hQ : 2*g ≤ Q := (le_div_iff₀ hg).mp (le_trans (b:=2+4/((n:ℝ)-2))
    (by
      have hh : 0 ≤ 4/((n:ℝ)-2) := by apply div_nonneg <;> linarith
      linarith) (counting_ceiling C))
  have hτ : 0 ≤ τ := by
    rw [← C.uniform false (⟨0,by omega⟩ : Fin n)]
    exact Finset.sum_nonneg fun e _ => C.nonnegative _ e
  let den := if s then Q * W n + τ else Q * W n - τ
  have hden : (2*(W n:ℝ)-1)*g ≤ den := by
    have h := mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hQ)
    have := C.imbalance
    dsimp [den]; split <;> nlinarith
  have denpos : 0 < den := lt_of_lt_of_le (mul_pos (by linarith) hg) hden
  have hl := (size_bounds hn).2.1
  have nd := C.noDummies
  have hs : n ≤ 2^(depth n+2) := by
    simp only [depth,Nat.add_sub_cancel,pow_succ] at *
    unfold b delta at *
    omega
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by linarith : 0<(n:ℝ))
    (show (n:ℝ) ≤ 2^(depth n+2) by exact_mod_cast hs)
  simp [Real.logb_pow, Real.logb_self_eq_one] at hlog
  have logpos := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (by linarith : 1 ≤ (n:ℝ))
  change 0 ≤ g/den * Real.logb 2 n ∧ g/den * Real.logb 2 n ≤ _
  refine ⟨by positivity,?_⟩
  have hw : 2*(W n:ℝ)-1 = 48*(depth n:ℝ)+33 := by simp [W]; ring
  rw [hw] at hden
  have hrs : g/den ≤ 1/(48*(depth n:ℝ)+33) := (div_le_div_iff₀ denpos (by positivity)).2 (by linarith)
  calc
    _ ≤ 1/(48*(depth n:ℝ)+33) * ((depth n:ℝ)+2) := mul_le_mul hrs hlog logpos (by positivity)
    _ = _ := by unfold envelope; ring

theorem ceiling_limsup (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hn : ∀ k, 1026 ≤ N k)
    (Q τ g : ℕ → ℝ) (C : ∀ k, CountingCertificate (hn k) (Q k) (τ k) (g k)) (s : Bool) :
    limsup (fun k => certified s (N k) (Q k) (τ k) (g k)) atTop ≤ 1/48 := by
  have h := envelope_limit.comp (depth_tendsto.comp hN)
  exact (limsup_le_limsup (Eventually.of_forall fun k => (ceiling_envelope (C k) s).2)
    (isCoboundedUnder_le_of_le _ (fun k => (ceiling_envelope (C k) s).1)) h.isBoundedUnder_le).trans_eq
      h.limsup_eq


#print axioms counting_ceiling
#print axioms envelope_limit
#print axioms depth_tendsto
#print axioms ceiling_envelope
#print axioms ceiling_limsup

end MMS.Large

/-! ## Level counts, partition witnesses and attainment of the ceiling -/

namespace MMS.Large

open Filter
open scoped Topology

/-- Numbers of nodes and of continuing triples at a level of the tree. -/
def Tree.width : Tree → ℕ → ℕ
  | _,0 => 1
  | .leaf,_+1 => 0
  | .fork l r,k+1 => l.width k + r.width k

def Tree.continuing : Tree → ℕ → ℕ
  | .leaf,_ => 0
  | .fork _ _,0 => 1
  | .fork l r,k+1 => l.continuing k + r.continuing k

theorem next_width (u : Tree) (k : ℕ) : u.width (k+1) = 2*u.continuing k := by
  induction k generalizing u with
  | zero => cases u <;> simp [Tree.width,Tree.continuing]
  | succ k ih =>
    cases u <;> simp [Tree.width,Tree.continuing,ih,two_mul]
    omega

theorem continuing_count (d s k : ℕ) (hs : s ≤ 2^d) :
    (tree d s).continuing k = if k<d then 2^k else if k=d then s else 0 := by
  induction d generalizing s k with
  | zero =>
    simp only [pow_zero] at hs
    interval_cases s <;> cases k <;> rfl
  | succ d ih =>
    cases k with
    | zero => simp [tree,Tree.continuing]
    | succ k =>
      rw [tree,Tree.continuing,ih _ _ (min_le_right ..),ih _ _ (by rw [pow_succ] at hs; omega)]
      by_cases hk : k < d
      · simp [hk,Nat.succ_lt_succ hk,pow_succ,mul_two]
      · by_cases he : k=d <;> simp [hk,he]
        omega

theorem level_inventory (d s k : ℕ) (hs : s ≤ 2^d) :
    (tree d s).width k = if k ≤ d then 2^k else if k=d+1 then 2*s else 0 := by
  cases k with
  | zero => simp [Tree.width]
  | succ k =>
    rw [next_width,continuing_count d s k hs]
    by_cases hk : k<d <;> by_cases he : k=d <;> simp [hk,he,pow_succ]
    omega

theorem partition_equalBase {n} (hn : 1026 ≤ n) (t : Bool) : equalBase hn (partition hn t) := by
  intro j
  rw [bag_sum _ _ _ _ rfl,partition_sum,canonical_weight]

theorem canonical_count {n} (hn : 1026 ≤ n) (t : Bool) :
    (Finset.univ.filter fun j => T n + gap n ≤
      bundleDef (fun s e => deficit n s (tag hn false e)) (!t) (partition hn t) j).card = 2*b n+2 := by
  have eqn (j : Fin n) : (T n+gap n ≤
      bundleDef (fun s e => deficit n s (tag hn false e)) (!t) (partition hn t) j) ↔
      bad (rowAt hn j)=1 := by
    rw [bundleDef, partition_sum hn t (deficit n (!t)) j,(canonical_deficit n t _).2,add_le_add_iff_left]
    exact (threshold hn _ (legal_rows _ (rowAt_mem hn j))).symm
  have hb j : (if T n + gap n ≤ bundleDef (fun s e => deficit n s (tag hn false e))
      (!t) (partition hn t) j then (1:ℤ) else 0) = bad (rowAt hn j) := by
    simp only [eqn]
    rcases bad_bit (rowAt hn j) with h | h <;> simp [h]
  rw [Finset.card_filter]
  exact_mod_cast (show (∑ j, if T n+gap n ≤ bundleDef (fun s e => deficit n s (tag hn false e))
    (!t) (partition hn t) j then (1:ℤ) else 0) = 2*b n+2 by simp only [hb,bad_count])

/-- The two partitions differ even after forgetting all bundle and copy labels.
The top filler takes AAA in one and SSL' in the other. -/
theorem distinct_partitions {n} (hn : 1026 ≤ n) :
    ¬ ∃ σ : Equiv.Perm (Fin n), ∀ j f, classTest f →
      (bag hn (partition hn false) j).eval f = (bag hn (partition hn true) (σ j)).eval f := by
  rintro ⟨σ,h⟩
  let j : Fin n := ⟨0,by omega⟩
  have hj : rowAt hn j = .top := rfl
  have ev (f : Piece → ℤ) (hf : classTest f) :
      foldRows f false .top = foldRows f true (rowAt hn (σ j)) := by
    simpa only [bag_sum _ _ _ _ hf.1,partition_sum,hj] using h j f hf
  have topTest := ev (fillerFn topFlag) ⟨rfl,fun _ _ _ => rfl⟩
  have hr : rowAt hn (σ j) = .top := by
    simp only [fold_filler] at topTest
    simpa [topFlag] using topTest.symm
  let mark : Piece → ℤ := fun p => if p = .main 0 .a then 1 else 0
  have badEq := ev mark ⟨by decide,fun _ _ _ => rfl⟩
  rw [hr] at badEq
  exact (by decide : foldRows mark false .top ≠ foldRows mark true .top) badEq

theorem type_count {n : ℕ} (hn : 1026 ≤ n) (t : Bool) :
    (Finset.univ.filter fun i : Fin n => typeOf i=t).card = if t then n-n/2 else n/2 := by
  let i : Fin n := ⟨n/2,by omega⟩
  cases t with
  | false =>
    have h : (Finset.univ.filter fun j : Fin n => typeOf j=false) = Finset.Iio i := by
      ext j
      simp [typeOf,Fin.lt_def,i]
    rw [h,Fin.card_Iio]
    rfl
  | true =>
    have h : (Finset.univ.filter fun j : Fin n => typeOf j=true) = Finset.Ici i := by
      ext j
      simp [typeOf,Fin.le_def,i]
    rw [h,Fin.card_Ici]
    rfl

/-- A relabeling can give every marked bundle to an owner exactly when enough
owners are available. -/
theorem forced_by_count {n : ℕ} (S owners : Finset (Fin n)) :
    (∀ σ : Equiv.Perm (Fin n), ∃ j ∈ S, σ j ∉ owners) ↔ owners.card < S.card := by
  classical
  constructor
  · contrapose!
    intro h
    obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq h
    let e : {j // j ∈ S} ≃ {j // j ∈ U} := Fintype.equivOfCardEq (by simpa using hc.symm)
    exact ⟨e.extendSubtype, fun j hj => hu (e.extendSubtype_mem j hj)⟩
  · intro h σ
    by_contra! hbad
    have sub : S.map σ.toEmbedding ⊆ owners := by
      intro j hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hj
      exact hbad x hx
    have := Finset.card_le_card sub
    simp at this
    omega

noncomputable def paperCertificate {n} (hn : 1026 ≤ n) (hd : delta n = 0) :
    CountingCertificate hn 2 (T n) (gap n) where
  noDummies := hd
  positiveGap := sub_pos.mpr (eps_bounds hn).2
  imbalance := by dsimp [gap,T]; linarith
  D := fun t e => deficit n t (tag hn false e)
  nonnegative := fun t e => (deficit_bounds hn t e).1
  uniform := fun t j => (partition_sum hn t (deficit n t) j).trans (canonical_deficit n t _).1
  count := fun t => by rw [canonical_count]; unfold b; omega

theorem attains_ceiling (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (hn : ∀ k, 1026 ≤ N k)
    (hd : ∀ k, delta (N k) = 0) (s : Bool) :
    Tendsto (fun k => certified s (N k) 2 (T (N k)) (gap (N k))) atTop (𝓝 (1/48)) := by
  have hi := envelope_limit.comp (depth_tendsto.comp hN)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi _ (fun k => (ceiling_envelope (paperCertificate (hn k) (hd k)) s).2)
  intro k
  let n := N k
  have hp : (1:ℝ) < n := by exact_mod_cast (by have := hn k; change 1 < N k; omega)
  have hl : 0 < Real.logb 2 n := Real.logb_pos (by norm_num) hp
  have e : (1/(48*Real.logb 2 n)) * Real.logb 2 n = 1/48 := by field_simp
  rw [← e]
  unfold certified
  cases s
  · exact mul_le_mul_of_nonneg_right (normalized_gap (hn k)).1.le hl.le
  · exact mul_le_mul_of_nonneg_right (normalized_gap (hn k)).2.le hl.le

theorem first_inventory :
    W 1026 = 233 ∧ T 1026 = 131/128 ∧ gap 1026 = 125/128 ∧
    gap 1026 / (2*(W 1026:ℝ)-T 1026) = 125/59517 ∧
    gap 1026 / (2*(W 1026:ℝ)+T 1026) = 125/59779 := by
  have hw : W 1026 = 233 := by decide
  have hd : depth 1026 = 9 := by decide
  norm_num [hw,hd,T,gap,eps]


#print axioms next_width
#print axioms continuing_count
#print axioms level_inventory
#print axioms partition_equalBase
#print axioms canonical_count
#print axioms distinct_partitions
#print axioms type_count
#print axioms forced_by_count
#print axioms attains_ceiling
#print axioms first_inventory

end MMS.Large
