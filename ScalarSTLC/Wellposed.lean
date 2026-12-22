/-
Adapted for the one-input system from Haibo Lu's four-dimensional STLC
formalization (Apache-2.0). See SOURCES.md and THIRD-PARTY-APACHE-2.0.txt.
-/
module

public import ScalarSTLC.AC
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Successive integration on every finite time interval. Uniqueness means
agreement on that interval, independently of extensions to the rest of ℝ.
The conversion to vector absolute continuity adapts the public Audit.lean. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

variable {u : ℝ → ℝ} {T : ℝ}

theorem Admissible.integrable (hu : Admissible T u) (hT : 0 ≤ T) :
    IntervalIntegrable u volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  apply IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    hu.1.aemeasurable.aestronglyMeasurable 1
  filter_upwards [hu.2] with t ht
  exact abs_le.mpr ht

theorem Admissible.theta (hu : Admissible T u) (hT : 0 ≤ T) :
    IntervalIntegrable (fun t => θ (u t)) volume 0 T :=
  ((intervalIntegrable_const (c := (1:ℝ))).add (hu.integrable hT)).div_const 2

lemma ac_vector {p : ℝ → E} {T : ℝ}
    (h : ∀ i, AbsolutelyContinuousOnInterval (fun t => p t i) 0 T) :
    AbsolutelyContinuousOnInterval p 0 T := by
  have hi (i : Fin 4) : AbsolutelyContinuousOnInterval (fun t => p t i • coordVec i) 0 T :=
    (h i).smul contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  exact (((hi 0).add (hi 1)).add (hi 2) |>.add (hi 3)).congr (fun t _ => expand (p t))

private lemma primitive_AC {f : ℝ → ℝ} (x₀ : ℝ) (hT : 0 ≤ T)
    (hf : IntervalIntegrable f volume 0 T) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧ AbsolutelyContinuousOnInterval x 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt x (f t) t := by
  have h0 : (0:ℝ) ∈ uIcc 0 T := left_mem_uIcc
  refine ⟨fun t => x₀ + ∫ s in (0:ℝ)..t, f s, by simp, ?_, ?_⟩
  · exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).add
      (hf.absolutelyContinuousOnInterval_intervalIntegral h0)
  · apply (ae_restrict_iff' measurableSet_Icc).mpr
    filter_upwards [hf.ae_hasDerivAt_integral] with t h ht
    exact (h (by rwa [uIcc_of_le hT]) 0 h0).const_add _

theorem exists_solution_Y (k : ℕ) (ε : ℝ) (hT : 0 ≤ T) (p₀ : E) (hu : Admissible T u) :
    ∃ p : ℝ → E, p 0 = p₀ ∧ Solves (Y k ε) T p u := by
  have hi := hu.integrable hT
  have ht := hu.theta hT
  obtain ⟨x,hx,ax,dx⟩ := primitive_AC (p₀ 0) hT hi
  have hc' : IntervalIntegrable (fun t => (1-u t)*x t) volume 0 T :=
    ((intervalIntegrable_const (c := (1:ℝ))).sub hi).mul_continuousOn ax.continuousOn
  obtain ⟨c,hc,ac,dc⟩ := primitive_AC (p₀ 1) hT hc'
  have hy' := (ht.mul_continuousOn ax.continuousOn).mul_continuousOn ac.continuousOn
  obtain ⟨y,hy,ay,dy⟩ := primitive_AC (p₀ 2) hT hy'
  have cx := ax.continuousOn
  have cc := ac.continuousOn
  have cy := ay.continuousOn
  have hq : ContinuousOn (fun t => q (x t) (c t) (y t)^2) (uIcc 0 T) := by
    unfold q
    fun_prop
  have hz' := ((ht.mul_continuousOn hq).sub
    ((cx.pow 2).mul (cy.pow 2)).intervalIntegrable).add
      ((cx.pow (2*k)).intervalIntegrable.const_mul ε)
  obtain ⟨z,hz,az,dz⟩ := primitive_AC (p₀ 3) hT hz'
  refine ⟨fun t => vec (x t) (c t) (y t) (z t), by simp [hx,hc,hy,hz], ?_,hu,?_⟩
  · apply ac_vector
    intro i
    fin_cases i
    · exact ax
    · exact ac
    · exact ay
    · exact az
  · filter_upwards [dx,dc,dy,dz] with t h₁ h₂ h₃ h₄
    rw [perturbation]
    exact vec_deriv h₁ h₂ h₃ h₄

private lemma eq_of_deriv {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 T)
    (hg : AbsolutelyContinuousOnInterval g 0 T) (h0 : f 0 = g 0)
    (h : ∀ᵐ t ∂volume.restrict (Icc 0 T), deriv f t = deriv g t) :
    EqOn f g (Icc 0 T) := by
  intro t ht
  have he : (∫ s in (0:ℝ)..t, deriv f s) = ∫ s in (0:ℝ)..t, deriv g s := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le ht.1]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) h
  rw [(AC.subinterval hf le_rfl ht.1 ht.2).integral_deriv_eq_sub,
    (AC.subinterval hg le_rfl ht.1 ht.2).integral_deriv_eq_sub,h0] at he
  exact sub_left_injective he

theorem uniqueness_Y {k : ℕ} {ε : ℝ} {p r : ℝ → E}
    (hp : Solves (Y k ε) T p u) (hr : Solves (Y k ε) T r u)
    (h0 : p 0 = r 0) : EqOn p r (Icc 0 T) := by
  have step (i : Fin 4)
      (eq : ∀ t ∈ Icc 0 T, rhs (Y k ε) (p t) (u t) i = rhs (Y k ε) (r t) (u t) i) :
      ∀ t ∈ Icc 0 T, p t i = r t i := by
    have ha : AbsolutelyContinuousOnInterval (fun t => p t i) 0 T :=
      (proj i).lipschitzWith.comp_absolutelyContinuousOnInterval hp.1
    have hb : AbsolutelyContinuousOnInterval (fun t => r t i) 0 T :=
      (proj i).lipschitzWith.comp_absolutelyContinuousOnInterval hr.1
    have hc := eq_of_deriv ha hb (by simp [h0]) (by
      filter_upwards [hp.2.2,hr.2.2,ae_restrict_mem measurableSet_Icc] with t ht ht' hm
      rw [(coords_deriv.mp ht i).deriv,(coords_deriv.mp ht' i).deriv,eq t hm])
    exact fun _ ht => hc ht
  have hx := step 0 (by intro t _; simp [perturbation])
  have hc := step 1 (by intro t ht; simp [perturbation,hx t ht])
  have hy := step 2 (by intro t ht; simp [perturbation,hx t ht,hc t ht])
  have hz := step 3 (by intro t ht; simp [perturbation,hx t ht,hc t ht,hy t ht])
  intro t ht
  ext i
  fin_cases i
  · exact hx t ht
  · exact hc t ht
  · exact hy t ht
  · exact hz t ht

/-- Well-posedness for an arbitrary initial state, on the interval itself. -/
def WellPosed (F : Fields) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∀ p₀ : E, ∀ u : ℝ → ℝ, Admissible T u →
    ∃ p : ℝ → E, p 0 = p₀ ∧ Solves F T p u ∧
      ∀ r : ℝ → E, r 0 = p₀ → Solves F T r u → EqOn p r (Icc 0 T)

theorem wellPosed_Y (k : ℕ) (ε : ℝ) : WellPosed (Y k ε) := by
  intro T ht p₀ u hu
  obtain ⟨p,hp₀,hp⟩ := exists_solution_Y k ε ht p₀ hu
  exact ⟨p,hp₀,hp,fun _ hr₀ hr => uniqueness_Y hp hr (hp₀.trans hr₀.symm)⟩

theorem wellPosed_X : WellPosed X := by
  have h : Y 1 0 = X := by simp [Y,X]
  exact h ▸ wellPosed_Y 1 0

/-- Bounded admissible inputs and continuity of the fields make the
coordinates Lipschitz on the compact interval of any given solution. -/
lemma Solves.coord_lipschitz {F : Fields} {p : ℝ → E} {τ : ℝ} {u : ℝ → ℝ}
    (hs : Solves F τ p u) (hτ : 0 ≤ τ) (hc : ∀ j, Continuous (F j)) (i : Fin 4) :
    ∃ K, LipschitzOnWith K (fun t => p t i) (Icc 0 τ) := by
  have hp := hs.1.continuousOn
  rw [uIcc_of_le hτ] at hp
  have hf (j : Fin 2) : ContinuousOn (fun t => F j (p t) i) (Icc 0 τ) :=
    ((proj i).continuous.comp (hc j)).comp_continuousOn hp
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hf 0).abs.add (hf 1).abs)
  have ha : AbsolutelyContinuousOnInterval (fun t => p t i) 0 τ :=
    (proj i).lipschitzWith.comp_absolutelyContinuousOnInterval hs.1
  have hd : ∀ᵐ t ∂volume.restrict (Icc 0 τ),
      ∃ v, HasDerivAt (fun t => p t i) v t ∧ |v| ≤ (B.toNNReal : ℝ) := by
    filter_upwards [hs.2.1.2,hs.2.2,ae_restrict_mem measurableSet_Icc] with t ht hu hm
    refine ⟨_,coords_deriv.mp hu i,?_⟩
    change |F 0 (p t) i + u t * F 1 (p t) i| ≤ _
    have hb := hB t hm
    change ‖|F 0 (p t) i| + |F 1 (p t) i|‖ ≤ B at hb
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at hb
    refine (abs_add_le ..).trans (le_trans ?_ (hb.trans (Real.le_coe_toNNReal B)))
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ht))
  refine ⟨B.toNNReal,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
  intro s hs' t ht'
  rcases le_total t s with h|h
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact AC.increment ha ht'.1 h hs'.2 hd
  · rw [dist_comm,dist_comm s t,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact AC.increment ha hs'.1 h ht'.2 hd

/-- §1, exact-time convention. Wait at the drift equilibrium before replaying
the original control. A Borel representative bounded everywhere suffices. -/
theorem reachable_exact {F : Fields} (he : F 0 0 = 0) (hc : ∀ j, Continuous (F j))
    (hT : 0 ≤ T) :
    reachable F T = {w | ∃ (p : ℝ → E) (u : ℝ → ℝ), p 0 = 0 ∧ p T = w ∧
      Measurable u ∧ (∀ t, |u t| ≤ 1) ∧ Solves F T p u} := by
  ext w
  constructor
  · rintro ⟨τ,hτ,p,v,h₀,hw,hs⟩
    let d := T - τ
    have hd : 0 ≤ d := sub_nonneg.mpr hτ.2
    let γ := fun t : ℝ => p (max (t-d) 0)
    have hv := hs.2.1.1.aemeasurable
    let v' := hv.mk v
    let u := fun t : ℝ => if t ≤ d then 0 else max (-1) (min (v' (t-d)) 1)
    have hm : Measurable u := by
      have hv' : Measurable v' := hv.measurable_mk
      unfold u
      exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        (measurable_const.max ((hv'.comp (measurable_id.sub measurable_const)).min measurable_const))
    have hb (t : ℝ) : |u t| ≤ 1 := by
      unfold u
      split
      · norm_num
      exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
    refine ⟨γ,u,?_,?_,hm,hb,?_,⟨hm.nullMeasurable,Eventually.of_forall (fun t => abs_le.mp (hb t))⟩,?_⟩
    · simp [γ,h₀,hd]
    · simp [γ,d,max_eq_left hτ.1,hw]
    · apply ac_vector
      intro i
      obtain ⟨K,hK⟩ := hs.coord_lipschitz hτ.1 hc i
      have h' := hK.comp
        ((LipschitzWith.id.sub (LipschitzWith.const d)).max_const 0).lipschitzOnWith
        (s := Icc (0:ℝ) T) (by
          intro t ht
          exact ⟨le_max_right _ _,max_le (by change t-d ≤ τ; unfold d; linarith [ht.2]) hτ.1⟩)
      rw [← uIcc_of_le hT] at h'
      exact h'.absolutelyContinuousOnInterval
    · have hold : ∀ᵐ t ∂volume, t ∈ Icc 0 τ →
          (v t ∈ Icc (-1:ℝ) 1 ∧ v t = v' t ∧ HasDerivAt p (rhs F (p t) (v t)) t) := by
        apply (ae_restrict_iff' measurableSet_Icc).mp
        filter_upwards [hs.2.1.2,hv.ae_eq_mk,hs.2.2] with t hu hgt hder
        exact ⟨hu,hgt,hder⟩
      have hne : ∀ᵐ t : ℝ ∂volume, t ≠ d := by rw [ae_iff]; simp
      have hshift := (measurePreserving_sub_right volume d).quasiMeasurePreserving.ae hold
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hne,hshift] with t ht ho hmem
      rcases lt_or_gt_of_ne ht with h|h
      · have eq (r : ℝ) (hr : r ≤ d) : γ r = 0 := by
          simp only [γ,max_eq_right (sub_nonpos.mpr hr),h₀]
        rw [eq t h.le,show u t = 0 from ite_eq_left h.le,rhs,he,zero_smul,add_zero]
        apply (hasDerivAt_const t (0:E)).congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds h] with r hr
        exact eq r (le_of_lt hr)
      · obtain ⟨ha,hv',hder⟩ := ho ⟨sub_nonneg.mpr h.le,by unfold d; linarith [hmem.2]⟩
        have hu : u t = v (t-d) := by
          simp only [u,ite_eq_right h.not_ge,← hv',min_eq_left ha.2,max_eq_right ha.1]
        have hγ (r : ℝ) (hr : d ≤ r) : γ r = p (r-d) := by
          simp only [γ,max_eq_left (sub_nonneg.mpr hr)]
        rw [hu,hγ t h.le]
        have hh := hder.scomp t ((hasDerivAt_id' t).sub_const d)
        rw [one_smul] at hh
        apply hh.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds h] with r hr
        exact hγ r (le_of_lt hr)
  · rintro ⟨p,u,h₀,hw,_,_,hs⟩
    exact ⟨T,⟨hT,le_rfl⟩,p,u,h₀,hw,hs⟩

theorem Regular.exact_time {F : Fields} (hr : Regular F) (hT : 0 ≤ T) :
    reachable F T = {w | ∃ (p : ℝ → E) (u : ℝ → ℝ), p 0 = 0 ∧ p T = w ∧
      Measurable u ∧ (∀ t, |u t| ≤ 1) ∧ Solves F T p u} :=
  reachable_exact hr.1 (fun j => continuous_iff_continuousAt.mpr
    (fun p => (hr.2.2 j p).continuousAt)) hT

end ScalarSTLC
