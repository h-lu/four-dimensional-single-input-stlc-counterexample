module

public import ScalarSTLC.AC
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Smooth weight of the frozen manuscript, §3. The scale is fixed for
one trajectory only. No differentiation of the peak is involved. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Weight
open Real

def δ (a : ℝ) := a / exp (1 / (8*a^2))
def den (d x : ℝ) := 2 + log (1 + x^2/d^2) / 2
def U (d x : ℝ) := (den d x)⁻¹
def D (d x : ℝ) := x^2 / (x^2 + d^2) * (U d x)^2
def W (d x : ℝ) := U d x - x^2 / 2
def F (d x y : ℝ) := -x * W d x * y^2
def slope (d x c y u : ℝ) :=
  -u * (W d x - D d x - x^2)*y^2 - 2*θ u*x^2*W d x*y*c

variable {d a x : ℝ}

lemma δ_pos (ha : 0 < a) : 0 < δ a := by unfold δ; positivity

lemma den_ge (d x : ℝ) : 2 ≤ den d x := by
  have h : 1 ≤ 1 + x^2 / d^2 := le_add_of_nonneg_right (by positivity)
  exact le_add_of_nonneg_right (div_nonneg (log_nonneg h) (by norm_num))

lemma den_pos (d x : ℝ) : 0 < den d x := by linarith [den_ge d x]

lemma smooth (d : ℝ) : ContDiff ℝ 1 (W d) := by
  have hc : ContDiff ℝ 1 (fun x : ℝ => 1 + x^2/d^2) := by
    simp only [div_eq_mul_inv]
    fun_prop
  have hl := hc.log (fun x => by positivity)
  have hd : ContDiff ℝ 1 (den d) := contDiff_const.add (hl.div_const 2)
  have hu : ContDiff ℝ 1 (U d) := hd.inv (fun x => (den_pos d x).ne')
  exact hu.sub ((contDiff_id.pow 2).div_const 2)

lemma U_deriv (hd : 0 < d) (x : ℝ) :
    HasDerivAt (U d) (-(x / (x^2+d^2)) * U d x ^ 2) x := by
  have hs : 0 < 1 + x^2/d^2 := by positivity
  have he : HasDerivAt (den d) (x / (x^2+d^2)) x := by
    have h := ((((((hasDerivAt_id' x).pow 2).div_const (d^2)).const_add 1).log
      hs.ne').div_const 2).const_add 2
    convert h using 1 <;> try rfl
    norm_num [Pi.pow_apply]
    have : 0 < x^2 + d^2 := by positivity
    field_simp
    ring
  have h := he.inv (den_pos d x).ne'
  convert h using 1 <;> try rfl
  simp only [U, inv_pow, div_eq_mul_inv]

lemma W_deriv (hd : 0 < d) (x : ℝ) :
    ∃ v : ℝ, HasDerivAt (W d) v x ∧ x*v = -D d x - x^2 := by
  refine ⟨_, (U_deriv hd x).fun_sub (((hasDerivAt_id' x).pow 2).div_const 2), ?_⟩
  norm_num [D]
  ring

lemma F_deriv {x y : ℝ → ℝ} {t u c : ℝ} (hd : 0 < d) (hx : HasDerivAt x u t)
    (hy : HasDerivAt y (θ u*x t*c) t) :
    HasDerivAt (fun s => F d (x s) (y s)) (slope d (x t) c (y t) u) t := by
  obtain ⟨v,hv,he⟩ := W_deriv hd (x t)
  have h := (hx.neg.fun_mul (hv.comp t hx)).fun_mul (hy.pow 2)
  convert h using 1 <;> try rfl
  norm_num [slope, Function.comp_def, Pi.pow_apply]
  linear_combination u * y t^2 * he

lemma U_bounds (ha : 0 < a) (ha' : a ≤ 1 / 16) (hx : |x| ≤ a) :
    7*a^2 ≤ U (δ a) x ∧ U (δ a) x ≤ 1/2 := by
  let r := 1 / (8*a^2)
  have hr : 0 < r := by unfold r; positivity
  have h₁ : 1 ≤ exp r := one_le_exp_iff.mpr hr.le
  have h₂ : x^2 / δ a ^ 2 ≤ exp r ^ 2 := by
    rw [div_le_iff₀ (pow_pos (δ_pos ha) _), δ, div_pow,
      ← mul_div_assoc, mul_comm (exp r ^ 2)]
    rw [show 1 / (8*a^2) = r by rfl, mul_div_cancel_right₀ _ (by positivity)]
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have h₃ : 1 + x^2 / δ a ^ 2 ≤ 2 * exp r ^ 2 := by nlinarith
  have hlog := log_le_log (by positivity) h₃
  rw [log_mul (by norm_num) (by positivity), log_pow, log_exp] at hlog
  norm_num at hlog
  have hden : den (δ a) x ≤ 3 + r := by
    unfold den
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hprod : 7*a^2 * (3+r) ≤ 1 := by
    have he : a^2*r = 1/8 := by unfold r; field_simp
    nlinarith [sq_le_sq₀ ha.le (by norm_num : (0:ℝ) ≤ 1/16) |>.mpr ha']
  constructor
  · rw [U, ← one_div, le_div_iff₀ (den_pos _ _)]
    exact (mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 7*a^2)).trans hprod
  · rw [U, inv_le_iff_one_le_mul₀ (den_pos _ _)]
    linarith [den_ge (δ a) x]

lemma D_bounds (hd : 0 < d) (x : ℝ) : 0 ≤ D d x ∧ D d x ≤ U d x ^ 2 := by
  unfold D
  refine ⟨by positivity, mul_le_of_le_one_left (sq_nonneg _) ?_⟩
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg d)) (by positivity)

lemma D_outer (hd : 0 < d) (hx : d ≤ |x|) : U d x ^ 2 / 2 ≤ D d x := by
  have h : d^2 ≤ x^2 := by
    simpa using pow_le_pow_left₀ hd.le hx 2
  have hb : 1/2 ≤ x^2/(x^2+d^2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold D
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (U d x))]

end Weight
end ScalarSTLC
