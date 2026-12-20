module

public import ScalarSTLC.Weight

/-! The two endpoint calculations control every value in the closed interval
by affinity. The loss is localized at |x| < δ. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Weight

variable {a x c y u d : ℝ}

lemma outer {w v U Q : ℝ} (hU : 7*a^2 ≤ U)
    (hw : 0 ≤ w) (hwU : w ≤ U) (hv : U^2/2 ≤ v) (y : ℝ) :
    Q^2 / 8 + a^4*y^2 ≤ Q^2 - w*y*Q + v*y^2 := by
  have h₁ : w^2 ≤ U^2 := pow_le_pow_left₀ hw hwU 2
  have h₂ : (7*a^2)^2 ≤ U^2 := pow_le_pow_left₀ (by positivity) hU 2
  have h₃ : a^4 ≤ v - w^2/3 := by nlinarith only [h₁,h₂,hv,show 0 ≤ a^4 by positivity]
  linarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg y),
    sq_nonneg (3*Q-2*w*y), sq_nonneg Q]

lemma inner {w v : ℝ} (ha : a^4 ≤ 1/16) (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hv : 0 ≤ v) (hx : |x| ≤ d) (c y : ℝ) :
    q x c y ^ 2 / 8 + a^4*y^2 - 2*d^4*c^2 ≤
      q x c y ^ 2 - w*y*q x c y + v*y^2 := by
  let Q := q x c y
  have h₁ : w^2 ≤ (1/2 : ℝ)^2 := pow_le_pow_left₀ hw hw' 2
  have h₂ : Q^2/2 - y^2/8 ≤ Q^2 - w*y*Q + v*y^2 := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg y),
      mul_nonneg hv (sq_nonneg y), sq_nonneg (Q-w*y)]
  have h₃ : Q^2/8 + y^2/16 - 3/2*x^4*c^2 ≤ Q^2/2 - y^2/8 := by
    unfold Q q
    linarith only [sq_nonneg (2*x^2*c + y/2)]
  have h₄ : x^4 ≤ d^4 := by rw [← (show Even (4:ℕ) from even_two_mul 2).pow_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 4
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg c)
  have h₆ := mul_le_mul_of_nonneg_right ha (sq_nonneg y)
  change Q^2/8 + a^4*y^2 - 2*d^4*c^2 ≤ Q^2 - w*y*Q + v*y^2
  linarith only [h₂,h₃,h₅,h₆,show 0 ≤ x^4*c^2 by positivity]

lemma endpoint_bounds (ha : 0 < a) (ha' : a ≤ 1/16) (hx : |x| ≤ a)
    (c y : ℝ) (hd : d = δ a) :
    (q x c y ^ 2 / 8 + a^4*y^2 - 2*d^4*c^2 ≤
      q x c y ^ 2 - W d x*y*q x c y + D d x*y^2) ∧
    (a^4*y^2 - 2*d^4*c^2 ≤ (U d x - 5*x^2/2 - D d x)*y^2) := by
  subst d
  obtain ⟨hU,hu⟩ := U_bounds ha ha' hx
  obtain ⟨hD,hD'⟩ := D_bounds (δ_pos ha) x
  have hx' : x^2 ≤ a^2 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have ha₂ : a^2 ≤ (1/16 : ℝ)^2 := pow_le_pow_left₀ ha.le ha' 2
  have ha₄ : a^4 ≤ a^2 := pow_le_pow_of_le_one ha.le (by linarith) (by norm_num)
  have hw : 0 ≤ W (δ a) x := by unfold W; nlinarith
  have hw' : W (δ a) x ≤ U (δ a) x := sub_le_self _ (by positivity)
  have hl : 0 ≤ 2*δ a^4*c^2 := by positivity
  constructor
  · rcases le_total (δ a) |x| with h | h
    · exact (sub_le_self _ hl).trans (outer hU hw hw' (D_outer (δ_pos ha) h) y)
    · exact inner (by linarith) hw (hw'.trans hu) hD h c y
  · have hs : U (δ a) x ^ 2 ≤ U (δ a) x / 2 := by
      have hnn : 0 ≤ U (δ a) x := hw.trans hw'
      nlinarith
    have h : a^4 ≤ U (δ a) x - 5*x^2/2 - D (δ a) x := by linarith
    exact (sub_le_self _ hl).trans (mul_le_mul_of_nonneg_right h (sq_nonneg y))

/-- The smooth barrier estimate, pointwise in the original scalar control. -/
theorem density (ha : 0 < a) (ha' : a ≤ 1/16) (hx : |x| ≤ a)
    (hu : |u| ≤ 1) (c y : ℝ) :
    θ u * q x c y^2 / 8 + a^4*y^2 - 2*δ a^4*c^2 ≤
      θ u * q x c y^2 - x^2*y^2 + slope (δ a) x c y u := by
  obtain ⟨hp,hm⟩ := endpoint_bounds ha ha' hx c y rfl
  have hθ : 0 ≤ θ u := by unfold θ; linarith [(abs_le.mp hu).1]
  have hθ' : 0 ≤ 1 - θ u := by unfold θ; linarith [(abs_le.mp hu).2]
  have h := add_le_add (mul_le_mul_of_nonneg_left hp hθ) (mul_le_mul_of_nonneg_left hm hθ')
  unfold slope W q θ at *
  linarith only [h]

end Weight
end ScalarSTLC
