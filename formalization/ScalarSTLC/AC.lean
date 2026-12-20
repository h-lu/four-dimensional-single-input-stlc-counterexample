module

public import ScalarSTLC.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Consequences of the fundamental theorem of calculus for *arbitrary*
absolutely continuous solutions. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace AC

variable {f g : ℝ → ℝ} {a b T : ℝ}

/-- Composition with a C¹ scalar function is safe on the compact range. -/
lemma comp (hg : ContDiff ℝ 1 g) (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun t => g (f t)) a b := by
  obtain ⟨R, hR⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨K,hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : ℝ) R) (isCompact_closedBall _ _)
  apply hK.comp_absolutelyContinuousOnInterval _ hf
  intro t ht
  simpa [Metric.mem_closedBall] using hR t ht

lemma pow (hf : AbsolutelyContinuousOnInterval f a b) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun s => f s ^ n) a b :=
  comp (contDiff_id.pow n) hf

lemma subinterval (hf : AbsolutelyContinuousOnInterval f 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    AbsolutelyContinuousOnInterval f a b := by
  apply hf.mono
  rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hb))]
  exact Icc_subset_Icc ha hb

lemma compare (hf : AbsolutelyContinuousOnInterval f 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ deriv f t) :
    f a ≤ f b := by
  have h := intervalIntegral.integral_nonneg_of_ae_restrict hab
    (f := deriv f) (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc ha hb) hd)
  rw [(subinterval hf ha hab hb).integral_deriv_eq_sub] at h
  exact sub_nonneg.mp h

lemma increment {B : ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∃ v, HasDerivAt f v t ∧ |v| ≤ B) :
    |f b - f a| ≤ B * (b-a) := by
  have hi : AbsolutelyContinuousOnInterval (fun s : ℝ => B*s) 0 T :=
    (show ContDiff ℝ 1 (fun s : ℝ => B*s) by fun_prop).contDiffOn.absolutelyContinuousOnInterval
  have h₁ := compare (hi.sub hf) ha hab hb (by
    filter_upwards [hd] with t ht
    obtain ⟨v,hv,hB⟩ := ht
    rw [(((hasDerivAt_id' t).const_mul B).sub hv).deriv]
    linarith [(abs_le.mp hB).2])
  have h₂ := compare (hi.add hf) ha hab hb (by
    filter_upwards [hd] with t ht
    obtain ⟨v,hv,hB⟩ := ht
    rw [(((hasDerivAt_id' t).const_mul B).add hv).deriv]
    linarith [(abs_le.mp hB).1])
  simp only [Pi.sub_apply, Pi.add_apply] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end AC

/-- Variables exposed for one fixed admissible solution of the perturbed system. -/
structure Motion (k : ℕ) (ε T : ℝ) where
  x : ℝ → ℝ
  c : ℝ → ℝ
  y : ℝ → ℝ
  z : ℝ → ℝ
  u : ℝ → ℝ
  x0 : x 0 = 0
  c0 : c 0 = 0
  y0 : y 0 = 0
  z0 : z 0 = 0
  ax : AbsolutelyContinuousOnInterval x 0 T
  ac : AbsolutelyContinuousOnInterval c 0 T
  ay : AbsolutelyContinuousOnInterval y 0 T
  az : AbsolutelyContinuousOnInterval z 0 T
  step : ∀ᵐ t ∂volume.restrict (Icc 0 T),
    |u t| ≤ 1 ∧ HasDerivAt x (u t) t ∧ HasDerivAt c ((1-u t)*x t) t ∧
    HasDerivAt y (θ (u t)*x t*c t) t ∧
    HasDerivAt z (θ (u t)*q (x t) (c t) (y t)^2 - x t^2*y t^2 + ε * x t^(2*k)) t

namespace Motion

variable {k : ℕ} {ε T : ℝ}

/-- No regularity or switching hypothesis is added when passing to coordinates. -/
def ofSolves {p : ℝ → E} {u : ℝ → ℝ} (h0 : p 0 = 0) (h : Solves (Y k ε) T p u) :
    Motion k ε T where
  x t := p t 0
  c t := p t 1
  y t := p t 2
  z t := p t 3
  u := u
  x0 := by simp [h0]
  c0 := by simp [h0]
  y0 := by simp [h0]
  z0 := by simp [h0]
  ax := (proj 0).lipschitzWith.comp_absolutelyContinuousOnInterval h.1
  ac := (proj 1).lipschitzWith.comp_absolutelyContinuousOnInterval h.1
  ay := (proj 2).lipschitzWith.comp_absolutelyContinuousOnInterval h.1
  az := (proj 3).lipschitzWith.comp_absolutelyContinuousOnInterval h.1
  step := by
    filter_upwards [h.2.1.2, h.2.2] with t hu hd
    rw [perturbation] at hd
    have he := coords_deriv.mp hd
    exact ⟨abs_le.mpr hu, he 0, he 1, he 2, he 3⟩

variable (m : Motion k ε T)

lemma dx {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |m.x t - m.x s| ≤ t - s := by
  simpa only [one_mul] using AC.increment (B := 1) m.ax hs hst ht (by
    filter_upwards [m.step] with r hr
    exact ⟨_, hr.2.1, hr.1⟩)

lemma c_bound {a t : ℝ} (hx : ∀ s ∈ Icc 0 T, |m.x s| ≤ a) (ht : t ∈ Icc 0 T) :
    |m.c t| ≤ 2 * a * t := by
  have h := AC.increment (B := 2*a) m.ac le_rfl ht.1 ht.2 (by
    filter_upwards [m.step, ae_restrict_mem measurableSet_Icc] with s hs hmem
    refine ⟨_, hs.2.2.1, ?_⟩
    rw [abs_mul]
    have hu := abs_le.mp hs.1
    have hu' : |1-m.u s| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    exact mul_le_mul hu' (hx s hmem) (abs_nonneg _) (by norm_num))
  simpa [m.c0] using h

lemma peak (hT : 0 ≤ T) (hx : m.x T = 0) :
    ∃ s ∈ Icc 0 T, (∀ t ∈ Icc 0 T, |m.x t| ≤ |m.x s|) ∧ |m.x s| ≤ T/2 := by
  have hc : ContinuousOn m.x (Icc 0 T) := by
    simpa [uIcc_of_le hT] using m.ax.continuousOn
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc.abs
  have hl := m.dx le_rfl hs.1 hs.2
  have hr := m.dx hs.1 hs.2 le_rfl
  simp only [m.x0, sub_zero] at hl
  simp only [hx, zero_sub, abs_neg] at hr
  exact ⟨s, hs, fun _ ht => hm ht, by linarith⟩

end Motion
end ScalarSTLC
