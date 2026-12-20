module

public import ScalarSTLC.Lift

/-! The time bound in Theorem 1.1, with the manuscript's numerical constants. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

open Weight Real
namespace Weight

lemma exp_bound {a : ℝ} (ha : 0 < a) (k : ℕ) :
    exp (-(1 / (2*a^2))) ≤ 2^k * (k.factorial : ℝ) * a^(2*k) := by
  have hp := pow_div_factorial_le_exp (1 / (2*a^2)) (by positivity) k
  have hf : 0 < (k.factorial : ℝ) := by positivity
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
  calc
    1 = 2^k * (k.factorial : ℝ) * a^(2*k) * ((1 / (2*a^2))^k / k.factorial) := by
      rw [pow_mul, div_pow, mul_pow, one_pow]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

lemma delta_four (a : ℝ) :
    δ a ^ 4 = a^4 * exp (-(1 / (2*a^2))) := by
  rw [δ, div_pow, ← exp_nat_mul, exp_neg, ← div_eq_mul_inv]
  congr 2
  norm_num
  ring

lemma loss {a τ : ℝ} (ha : 0 < a) (hτ : 0 ≤ τ) (hat : a ≤ τ/2) (k : ℕ) :
    8/3 * δ a^4 * a^2 * τ^3 ≤
      2^k * (k.factorial : ℝ) / 12 * τ^8 * a^(2*k+1) := by
  rw [delta_four]
  have hp : a^5 ≤ (τ/2)^5 := pow_le_pow_left₀ ha.le hat 5
  calc
    _ ≤ 8/3 * (a^4 * (2^k * (k.factorial : ℝ) * a^(2*k))) * a^2 * τ^3 := by
      have he := exp_bound ha k
      gcongr
    _ = (8/3 * 2^k * (k.factorial : ℝ) * τ^3 * a^(2*k+1))*a^5 := by ring
    _ ≤ (8/3 * 2^k * (k.factorial : ℝ) * τ^3 * a^(2*k+1))*(τ/2)^5 :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end Weight

lemma cutoff_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < cutoff k ε := by
  unfold cutoff
  positivity

lemma cutoff_bound {k : ℕ} {ε τ : ℝ} (hε : 0 < ε)
    (hτ : 0 ≤ τ) (ht : τ ≤ cutoff k ε) :
    2^k * (k.factorial : ℝ) / 12 * τ^8 ≤ ε/(2*(2*(k:ℝ)+1)) := by
  let A : ℝ := 6*ε / ((2*(k:ℝ)+1)*2^k*k.factorial)
  have hA : 0 < A := by unfold A; positivity
  have h₁ : τ ≤ A ^ ((1:ℝ)/8) := ht.trans (min_le_right _ _)
  have h₂ := pow_le_pow_left₀ hτ h₁ 8
  have hr : (A ^ ((1:ℝ)/8))^8 = A := by
    simpa only [one_div, Nat.cast_ofNat] using rpow_inv_natCast_pow hA.le (by decide : (8:ℕ) ≠ 0)
  rw [hr] at h₂
  calc
    _ ≤ 2^k * (k.factorial : ℝ) / 12 * A :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := by unfold A; field_simp; ring

namespace Motion

variable {k : ℕ} {ε τ : ℝ} (m : Motion k ε τ)

/-- The comparison uses the maximum of this trajectory and no prescribed lower
bound on it. In particular it is uniform over measurable inputs. -/
theorem quantitative (hε : 0 < ε) (hτ : 0 ≤ τ) (hshort : τ ≤ 1/8)
    (hx : m.x τ = 0) {s : ℝ} (hs : s ∈ Icc 0 τ)
    (hm : ∀ t ∈ Icc 0 τ, |m.x t| ≤ |m.x s|) (haτ : |m.x s| ≤ τ/2) :
    |m.x s|^(2*k+1) * (ε/(2*(k:ℝ)+1) - 2^k * (k.factorial : ℝ) / 12 * τ^8) ≤ m.z τ := by
  rcases (abs_nonneg (m.x s)).eq_or_lt with hz|ha
  · have hz' : ∀ t ∈ Icc 0 τ, m.x t = 0 := fun t ht =>
      abs_nonpos_iff.mp ((hm t ht).trans_eq hz.symm)
    rw [← hz, zero_pow (Nat.succ_ne_zero _), zero_mul]
    exact m.flat hτ hε.le hz'
  have h := m.peak_inequality hε.le hx hs hm rfl ha (by linarith)
  have hl := loss ha hτ haτ k
  linarith only [h,hl]

theorem nonnegative (hε : 0 < ε) (hτ : 0 ≤ τ) (ht : τ ≤ cutoff k ε)
    (hx : m.x τ = 0) : 0 ≤ m.z τ := by
  obtain ⟨s,hs,hm,hat⟩ := m.peak hτ hx
  have h := m.quantitative hε hτ (ht.trans (min_le_left _ _)) hx hs hm hat
  refine le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr ?_)) h
  exact (cutoff_bound hε hτ ht).trans (div_le_div_of_nonneg_left hε.le
    (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]))

end Motion

theorem section_bound {k : ℕ} {ε T : ℝ} (hε : 0 < ε) (ht : T ≤ cutoff k ε) :
    Excludes (Y k ε) T := by
  rintro w ⟨⟨τ,hτ,p,u,h0,rfl,h⟩,hx⟩
  exact (Motion.ofSolves h0 h).nonnegative hε hτ.1 (hτ.2.trans ht) hx

theorem negative_axis_missing {k : ℕ} {ε T z : ℝ} (hε : 0 < ε)
    (ht : T ≤ cutoff k ε) (hz : z < 0) :
    vec 0 0 0 z ∉ reachable (Y k ε) T := by
  intro hw
  exact hz.not_ge (section_bound hε ht ⟨hw,rfl⟩)

lemma axis_norm (z : ℝ) : ‖vec 0 0 0 z‖ = |z| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp

theorem not_STLC_Y (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ¬ STLC (Y k ε) := by
  rintro ⟨T₀,h₀,h⟩
  let T := min T₀ (cutoff k ε)
  have ht : T ∈ Ioc 0 T₀ := ⟨lt_min h₀ (cutoff_pos k hε), min_le_left _ _⟩
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (h T ht))
  apply negative_axis_missing (k := k) (T := T) hε (min_le_right _ _)
    (show -(r/2) < 0 by linarith)
  apply hb
  rw [Metric.mem_ball, dist_zero_right, axis_norm, abs_neg, abs_of_pos (by positivity)]
  linarith

end ScalarSTLC
