/-
Copyright (c) 2026 The EconLean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: EconLean contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Tail-shaped adaptation and smallholder food security

A finite-state model in which a technology bundle has three channels: a mean
yield gain `m`, a moderate-risk-reduction slope `s`, and a tail-amplification
slope `t`. Yield in state `i` is

`yield a i = mu0 + m * a - sigma0 * g i + s * a * min (g i) kappa - t * a * h (g i)`.

The state-contingent gain is `a * phi (g i)` with
`phi x = m + s * min x kappa - t * h x`. Under the single-crossing assumption there is a
crossing state `istar` with `phi (g istar) = 0`; the crossing yield
`mu0 - sigma0 * g istar` is independent of `a`. The file formalizes the
state-level gain/loss, the yield CDF comparison at a common threshold, and the
decomposition of the net-income shortfall probability into a distribution
effect and a cost effect.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace AIClimateFoodSecurity

namespace TailRisk

/-- A finite-state agricultural economy with a tail-shaped technology. The
state space is linearly ordered so that the damage index can be strictly
increasing. -/
structure Model (ι : Type*) [Fintype ι] [LinearOrder ι] where
  /-- Probability of each climate state. -/
  p : ι → ℝ
  /-- Climate-state probabilities are positive. -/
  p_pos : ∀ i, 0 < p i
  /-- Climate-state probabilities sum to one. -/
  p_sum : ∑ i, p i = 1
  /-- Damage index of each climate state. -/
  g : ι → ℝ
  /-- The damage index is strictly increasing in the state order. -/
  g_strict : StrictMono g
  /-- The damage index is nonnegative. -/
  g_nonneg : ∀ i, 0 ≤ g i
  /-- Baseline mean yield. -/
  μ0 : ℝ
  /-- Mean-yield gain at full adoption. -/
  m : ℝ
  /-- Baseline climate sensitivity. -/
  σ0 : ℝ
  /-- Moderate-risk-reduction slope. -/
  s : ℝ
  /-- Tail-amplification slope. -/
  t : ℝ
  /-- Convex tail function, zero below the threshold. -/
  h : ℝ → ℝ
  /-- Tail threshold. -/
  κ : ℝ
  /-- Adoption-cost coefficient. -/
  c : ℝ
  /-- Subsistence line. -/
  Nbar : ℝ
  /-- Shortfall weight. -/
  lam : ℝ
  /-- The mean gain is nonnegative. -/
  m_nonneg : 0 ≤ m
  /-- The risk-reduction slope is nonnegative. -/
  s_nonneg : 0 ≤ s
  /-- The tail-amplification slope is nonnegative. -/
  t_nonneg : 0 ≤ t
  /-- The adoption cost is strictly positive. -/
  c_pos : 0 < c
  /-- The baseline climate sensitivity is strictly positive. -/
  σ0_pos : 0 < σ0
  /-- The risk-reduction slope does not exceed the baseline sensitivity. -/
  s_le_σ0 : s ≤ σ0
  /-- The shortfall weight is nonnegative. -/
  lam_nonneg : 0 ≤ lam
  /-- The baseline mean yield is strictly positive. -/
  μ0_pos : 0 < μ0
  /-- The subsistence line is strictly positive. -/
  Nbar_pos : 0 < Nbar

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (M : Model ι)

/-- The state-contingent technology gain per unit of adoption. Moderate risk
reduction is capped at the tail threshold; the convex tail term applies above
it. -/
def phi (x : ℝ) : ℝ :=
  M.m + M.s * min x M.κ - M.t * M.h x

/-- Yield in a state as a function of adoption intensity. -/
def yield (a : ℝ) (i : ι) : ℝ :=
  M.μ0 + M.m * a - M.σ0 * M.g i + M.s * a * min (M.g i) M.κ -
    M.t * a * M.h (M.g i)

/-- The adoption cost. -/
def cost (a : ℝ) : ℝ :=
  M.c * a ^ 2

/-- Net income: yield minus the adoption cost. -/
def net (a : ℝ) (i : ι) : ℝ :=
  M.yield a i - M.cost a

/-- The shortfall below the subsistence line. -/
def shortfall (a : ℝ) (i : ι) : ℝ :=
  max (M.Nbar - M.net a i) 0

/-- Probability that net income falls below the subsistence line. -/
def probShortfall (a : ℝ) : ℝ :=
  ∑ i, if M.net a i < M.Nbar then M.p i else 0

/-- Probability that yield falls below a threshold. -/
def probShortfallAt (a threshold : ℝ) : ℝ :=
  ∑ i, if M.yield a i < threshold then M.p i else 0

/-- Expected shortfall depth. -/
def expectedShortfall (a : ℝ) : ℝ :=
  ∑ i, M.p i * M.shortfall a i

/-- The farmer's below-target objective. -/
def utility (a : ℝ) : ℝ :=
  ∑ i, M.p i * M.net a i - M.lam * M.expectedShortfall a

/-- The single-crossing property at state `istar`: the state-contingent gain
is zero at `istar`, positive below it, and negative above it. -/
def TailCrossing (istar : ι) : Prop :=
  M.phi (M.g istar) = 0 ∧
    (∀ i, M.g i < M.g istar → 0 < M.phi (M.g i)) ∧
      (∀ i, M.g istar < M.g i → M.phi (M.g i) < 0)

/-- The yield at the crossing state, independent of adoption intensity. -/
def crossingYield (istar : ι) : ℝ :=
  M.μ0 - M.σ0 * M.g istar

end Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- Yield decomposes into the baseline yield plus adoption times the
state-contingent gain. -/
lemma yield_eq_add_phi (M : Model ι) (a : ℝ) (i : ι) :
    M.yield a i = M.μ0 - M.σ0 * M.g i + a * M.phi (M.g i) := by
  simp [Model.yield, Model.phi]
  ring

/-- Yield at zero adoption is the baseline. -/
lemma yield_zero (M : Model ι) (i : ι) :
    M.yield 0 i = M.μ0 - M.σ0 * M.g i := by
  simp [Model.yield]

/-- The baseline yield is strictly decreasing in the damage index. -/
lemma yield_zero_strictAnti (M : Model ι) {i j : ι} (hij : M.g i < M.g j) :
    M.yield 0 j < M.yield 0 i := by
  simp [Model.yield]
  have hg : 0 < M.g j - M.g i := sub_pos.mpr hij
  nlinarith [mul_pos M.σ0_pos hg]

/-- At the crossing state the yield equals the crossing yield. -/
lemma yield_at_crossing (M : Model ι) (a : ℝ) {istar : ι}
    (hcross : M.TailCrossing istar) :
    M.yield a istar = M.crossingYield istar := by
  rw [yield_eq_add_phi]
  simp [Model.crossingYield, hcross.1]

/-- Below the crossing damage, adoption raises yield. -/
lemma yield_gain_below_crossing (M : Model ι) {istar : ι}
    (hcross : M.TailCrossing istar) {a : ℝ} (ha : 0 < a) {i : ι}
    (hi : M.g i < M.g istar) :
    M.yield 0 i < M.yield a i := by
  rw [yield_eq_add_phi, yield_eq_add_phi]
  have hphi : 0 < M.phi (M.g i) := hcross.2.1 i hi
  have h : 0 < a * M.phi (M.g i) := mul_pos ha hphi
  linarith

/-- Above the crossing damage, adoption lowers yield. -/
lemma yield_loss_above_crossing (M : Model ι) {istar : ι}
    (hcross : M.TailCrossing istar) {a : ℝ} (ha : 0 < a) {i : ι}
    (hi : M.g istar < M.g i) :
    M.yield a i < M.yield 0 i := by
  rw [yield_eq_add_phi, yield_eq_add_phi]
  have hphi : M.phi (M.g i) < 0 := hcross.2.2 i hi
  have h : a * M.phi (M.g i) < 0 := mul_neg_of_pos_of_neg ha hphi
  linarith

/-- The net-income shortfall probability is the yield CDF at the cost-shifted
threshold. -/
lemma prob_shortfall_eq_at (M : Model ι) (a : ℝ) :
    M.probShortfall a = M.probShortfallAt a (M.Nbar + M.cost a) := by
  unfold Model.probShortfall Model.probShortfallAt Model.net
  apply Finset.sum_congr rfl
  intro i _
  have h : M.yield a i - M.cost a < M.Nbar ↔
      M.yield a i < M.Nbar + M.cost a := by
    constructor <;> intro h <;> linarith
  by_cases hc : M.yield a i - M.cost a < M.Nbar
  · have hc' : M.yield a i < M.Nbar + M.cost a := h.mp hc
    simp [hc, hc']
  · have hc' : ¬ M.yield a i < M.Nbar + M.cost a := fun h' => hc (h.mpr h')
    simp [hc, hc']

/-- Distribution effect: above the crossing threshold, the adopted shortfall
probability is at most the traditional probability at the same threshold. -/
lemma prob_shortfall_distribution_effect (M : Model ι) {istar : ι}
    (hcross : M.TailCrossing istar) {a : ℝ} (ha : 0 < a) {threshold : ℝ}
    (hth : M.crossingYield istar < threshold) :
    M.probShortfallAt a threshold ≤ M.probShortfallAt 0 threshold := by
  unfold Model.probShortfallAt
  apply Finset.sum_le_sum
  intro i _
  by_cases h : M.yield a i < threshold
  · have h0 : M.yield 0 i < threshold := by
      by_contra h0not
      have h0ge : threshold ≤ M.yield 0 i := le_of_not_gt h0not
      have hg_le : M.g i ≤ M.g istar := by
        by_contra hgnot
        have hg_gt : M.g istar < M.g i := lt_of_not_ge hgnot
        have hy : M.yield 0 i < M.yield 0 istar :=
          yield_zero_strictAnti M hg_gt
        have hcy : M.yield 0 istar = M.crossingYield istar := by
          simp [Model.yield, Model.crossingYield]
        linarith
      rcases lt_or_eq_of_le hg_le with hlt | heq
      · have hy : M.yield 0 i < M.yield a i :=
          yield_gain_below_crossing M hcross ha hlt
        linarith
      · have h0y : M.yield 0 i = M.crossingYield istar := by
          simp [Model.yield, Model.crossingYield, heq]
        linarith
    simp [h, h0]
  · by_cases h0 : M.yield 0 i < threshold
    · simp [h, h0]
      exact le_of_lt (M.p_pos i)
    · simp [h, h0]

/-- Distribution effect below the crossing: below the crossing threshold, the
traditional shortfall probability is at most the adopted probability. -/
lemma prob_shortfall_distribution_effect_below (M : Model ι) {istar : ι}
    (hcross : M.TailCrossing istar) {a : ℝ} (ha : 0 < a) {threshold : ℝ}
    (hth : threshold < M.crossingYield istar) :
    M.probShortfallAt 0 threshold ≤ M.probShortfallAt a threshold := by
  unfold Model.probShortfallAt
  apply Finset.sum_le_sum
  intro i _
  by_cases h0 : M.yield 0 i < threshold
  · have h : M.yield a i < threshold := by
      have hg_gt : M.g istar < M.g i := by
        by_contra hgnot
        have hg_le : M.g i ≤ M.g istar := le_of_not_gt hgnot
        rcases lt_or_eq_of_le hg_le with hlt | heq
        · have hy : M.yield 0 istar < M.yield 0 i :=
            yield_zero_strictAnti M hlt
          have hcy : M.yield 0 istar = M.crossingYield istar := by
            simp [Model.yield, Model.crossingYield]
          linarith
        · have hcy : M.yield 0 i = M.crossingYield istar := by
            simp [Model.yield, Model.crossingYield, heq]
          linarith
      have hy : M.yield a i < M.yield 0 i :=
        yield_loss_above_crossing M hcross ha hg_gt
      linarith
    simp [h0, h]
  · by_cases h : M.yield a i < threshold
    · simp [h0, h]
      exact le_of_lt (M.p_pos i)
    · simp [h0, h]

/-- Cost effect: the cost-shifted traditional probability is at least the
traditional probability at the original threshold. -/
lemma prob_shortfall_cost_effect (M : Model ι) {a : ℝ} (hcost : 0 ≤ M.cost a) :
    M.probShortfall 0 ≤ M.probShortfallAt 0 (M.Nbar + M.cost a) := by
  rw [prob_shortfall_eq_at]
  have hc0 : M.cost 0 = 0 := by simp [Model.cost]
  rw [hc0, add_zero]
  unfold Model.probShortfallAt
  apply Finset.sum_le_sum
  intro i _
  by_cases h : M.yield 0 i < M.Nbar
  · have h' : M.yield 0 i < M.Nbar + M.cost a := by linarith
    simp [h, h']
  · by_cases h' : M.yield 0 i < M.Nbar + M.cost a
    · simp [h, h']
      exact le_of_lt (M.p_pos i)
    · simp [h, h']

/-- Exact decomposition of the net-income shortfall probability into the
distribution effect and the cost effect. -/
lemma prob_shortfall_decomposition (M : Model ι) (a : ℝ) :
    M.probShortfall a - M.probShortfall 0 =
      (M.probShortfall a - M.probShortfallAt 0 (M.Nbar + M.cost a)) +
        (M.probShortfallAt 0 (M.Nbar + M.cost a) - M.probShortfall 0) := by
  ring

end TailRisk

end AIClimateFoodSecurity
