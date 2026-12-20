/-
Adapted for the one-input system from Haibo Lu's four-dimensional STLC
formalization (Apache-2.0). See SOURCES.md and THIRD-PARTY-APACHE-2.0.txt.
-/
module

public import ScalarSTLC.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Polynomial certificates and total-order jets of both vector fields.
The projection argument adapts the Palomar distribution's Statement.lean.
The coordinate derivative identification comes from the released Audit.lean. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

private abbrev Poly := MvPolynomial (Fin 4) ℝ

private def certificate (k : ℕ) (ε : ℝ) : Fin 2 → Fin 4 → Poly :=
  let x : Poly := MvPolynomial.X 0
  let c : Poly := MvPolynomial.X 1
  let y : Poly := MvPolynomial.X 2
  let h : Poly := MvPolynomial.C (1/2)
  let Q := (MvPolynomial.C 2 * x^2 * c + y)^2
  ![![0, x, h*x*c, h*Q - x^2*y^2 + MvPolynomial.C ε*x^(2*k)],
    ![1, -x, h*x*c, h*Q]]

theorem polynomial_Y (k : ℕ) (ε : ℝ) : PolynomialFields (Y k ε) := by
  intro j i
  refine ⟨certificate k ε j i, ?_⟩
  intro p
  fin_cases j <;> fin_cases i <;>
    simp [certificate, Y, X₀, X₁, ez, q] <;> ring

@[simp] theorem Y_zero (k : ℕ) : Y k 0 = X := by
  simp [Y, X]

theorem polynomial_X : PolynomialFields X := by
  simpa only [Y_zero] using polynomial_Y 1 0

private theorem analytic_eval (P : Poly) (p : E) :
    AnalyticAt ℝ (fun r : E => MvPolynomial.eval (⇑r) P) p := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : E => a) p)
  | add _ _ hf hg => simpa only [map_add] using hf.fun_add hg
  | mul_X _ i hf =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hf.fun_mul ((proj i).analyticAt p)

theorem PolynomialFields.analytic {F : Fields} (h : PolynomialFields F) (j : Fin 2) (p : E) :
    AnalyticAt ℝ (F j) p := by
  apply coords_analytic
  intro i
  obtain ⟨P, hP⟩ := h j i
  simp_rw [← hP]
  exact analytic_eval P p

theorem regular_X : Regular X := by
  exact ⟨by simp [X, X₀, q], polynomial_X, polynomial_X.analytic⟩

theorem regular_Y {k : ℕ} (hk : 1 ≤ k) (ε : ℝ) : Regular (Y k ε) := by
  refine ⟨?_, polynomial_Y k ε, (polynomial_Y k ε).analytic⟩
  simp [Y, X₀, q, zero_pow (show 2*k ≠ 0 by omega)]

/-- This is the iterated Fréchet derivative on *all four state variables*. -/
theorem vanish {n m : ℕ} (hn : n < m) :
    iteratedFDeriv ℝ n (fun p : E => p 0 ^ m) 0 = 0 := by
  have h : iteratedFDeriv ℝ n (fun t : ℝ => t ^ m) 0 = 0 := by
    rw [iteratedFDeriv_eq_equiv_comp]
    simp [Function.comp_apply, iteratedDeriv_pow, Nat.sub_ne_zero_of_lt hn]
  change iteratedFDeriv ℝ n ((fun t : ℝ => t ^ m) ∘ proj 0) 0 = 0
  rw [(proj 0).iteratedFDeriv_comp_right]
  · rw [map_zero, h]
    rfl
  · exact (contDiff_id.pow m : ContDiff ℝ n (fun t : ℝ => t ^ m))
  · exact le_rfl

theorem jet_Y {N k : ℕ} (hN : N < 2*k) (ε : ℝ) : SameJet N (Y k ε) X := by
  intro j n hn
  fin_cases j
  · have hx : ContDiffAt ℝ n (fun p : E => p 0 ^ (2*k)) 0 :=
      ((proj 0).contDiff.pow _).contDiffAt
    have hg : ContDiffAt ℝ n (fun p : E => p 0 ^ (2*k) • (ε • ez)) 0 :=
      hx.smul contDiffAt_const
    change iteratedFDeriv ℝ n (X₀ + (fun p : E => p 0 ^ (2*k) • (ε • ez))) 0 =
      iteratedFDeriv ℝ n X₀ 0
    have hb : ContDiffAt ℝ n X₀ 0 := (regular_X.2.2 0 0).contDiffAt
    rw [iteratedFDeriv_add_apply hb hg, iteratedFDeriv_smul_const_apply hx,
      vanish (hn.trans_lt hN)]
    rw [add_eq_left]
    ext v
    simp
  · rfl

theorem mixed_eq {f : E → E} (hf : ∀ p, AnalyticAt ℝ f p)
    (n : ℕ) (i : Fin n → Fin 4) (p : E) :
    mixed n i f p = iteratedFDeriv ℝ n f p (fun k => coordVec (i k)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) p :=
      ((hf p).contDiffAt (n := ↑(n + 1))).differentiableAt_iteratedFDeriv
        (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    change deriv (fun t : ℝ => mixed n (Fin.tail i) f (p + t • coordVec (i 0))) 0 = _
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp_rw [ih]
    let d : E := coordVec (i 0)
    let a : ℝ → E := fun t => p + t • d
    have ha : HasDerivAt a d 0 := by
      simpa only [a, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add p
    let F := fun y => iteratedFDeriv ℝ n f y (fun k => coordVec (Fin.tail i k))
    have hF : HasFDerivAt F (fderiv ℝ F p) (a 0) := by
      rw [show a 0 = p by simp [a]]
      exact (hd.continuousMultilinear_apply_const _).hasFDerivAt
    exact (hF.comp_hasDerivAt 0 ha).deriv

theorem mixed_Y {N k : ℕ} (hN : N < 2*k) (ε : ℝ) : SameMixed N (Y k ε) X := by
  intro j n hn i
  rw [mixed_eq ((polynomial_Y k ε).analytic j), mixed_eq (polynomial_X.analytic j),
    jet_Y hN ε j n hn]


/-- On the first coordinate line the difference has precisely the advertised
monomial. In particular it does not disappear by cancellation with the base. -/
theorem drift_difference (k : ℕ) (ε s : ℝ) :
    Y k ε 0 (vec s 0 0 0) 3 - X 0 (vec s 0 0 0) 3 = ε*s^(2*k) := by
  simp [X,Y,ez,X₀,q]
  ring

theorem exact_degree (k : ℕ) (ε : ℝ) :
    iteratedDeriv (2*k)
      (fun s : ℝ => Y k ε 0 (vec s 0 0 0) 3 - X 0 (vec s 0 0 0) 3) 0 =
        ε * ((2*k).factorial : ℝ) := by
  simp_rw [drift_difference]
  rw [iteratedDeriv_const_mul_field ε (fun s : ℝ => s^(2*k)),iteratedDeriv_pow]
  simp [Nat.descFactorial_self]

theorem different_drift (k : ℕ) {ε : ℝ} (hε : 0 < ε) : Y k ε 0 ≠ X 0 := by
  intro h
  have he := drift_difference k ε 1
  rw [h,sub_self,one_pow,mul_one] at he
  exact hε.ne he

/-- The first possible discrepancy in the state jet is an actual discrepancy.
All directions are the first standard basis vector. -/
theorem first_discrepancy (k : ℕ) (ε : ℝ) :
    mixed (2*k) (fun _ => 0) (Y k ε 0) 0 3 -
    mixed (2*k) (fun _ => 0) (X 0) 0 3 = ε * ((2*k).factorial : ℝ) := by
  rw [mixed_eq ((polynomial_Y k ε).analytic 0), mixed_eq (polynomial_X.analytic 0)]
  have hx : ContDiffAt ℝ (2*k : ℕ) (fun p : E => p 0 ^ (2*k)) 0 :=
    ((proj 0).contDiff.pow _).contDiffAt
  have hg : ContDiffAt ℝ (2*k : ℕ) (fun p : E => p 0 ^ (2*k) • (ε • ez)) 0 :=
    hx.smul contDiffAt_const
  have hb : ContDiffAt ℝ (2*k : ℕ) X₀ 0 := (regular_X.2.2 0 0).contDiffAt
  have hm :
      iteratedFDeriv ℝ (2*k) (fun p : E => p 0 ^ (2*k)) 0 (fun _ => coordVec 0)
        = ((2*k).factorial : ℝ) := by
    change iteratedFDeriv ℝ (2*k) ((fun t : ℝ => t ^ (2*k)) ∘ proj 0) 0 _ = _
    have hpow : ContDiff ℝ (2*k : ℕ) (fun t : ℝ => t ^ (2*k)) := contDiff_id.pow _
    rw [(proj 0).iteratedFDeriv_comp_right hpow 0 le_rfl,
      map_zero,ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have h₀ : proj 0 (coordVec 0) = 1 := by simp [proj,coordVec]
    simp_rw [h₀]
    rw [← iteratedDeriv_eq_iteratedFDeriv,iteratedDeriv_pow]
    simp [Nat.descFactorial_self]
  change iteratedFDeriv ℝ (2*k) (X₀ + (fun p : E => p 0 ^ (2*k) • (ε • ez))) 0
    (fun _ => coordVec 0) 3 - iteratedFDeriv ℝ (2*k) X₀ 0 (fun _ => coordVec 0) 3 = _
  rw [iteratedFDeriv_add_apply hb hg, iteratedFDeriv_smul_const_apply hx]
  simp [hm,ez]
  ring

theorem mixed_iff {N k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    SameMixed N (Y k ε) X ↔ N < 2*k := by
  refine ⟨fun h => lt_of_not_ge fun hnk => ?_,fun h => mixed_Y h ε⟩
  have hh := first_discrepancy k ε
  rw [h 0 (2*k) hnk (fun _ => 0),sub_self] at hh
  exact (mul_pos hε (by exact_mod_cast Nat.factorial_pos (2*k))).ne hh

theorem jet_iff {N k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    SameJet N (Y k ε) X ↔ N < 2*k := by
  refine ⟨fun h => (mixed_iff hε).mp ?_,fun h => jet_Y h ε⟩
  intro j n hn i
  rw [mixed_eq ((polynomial_Y k ε).analytic j), mixed_eq (polynomial_X.analytic j),h j n hn]

end ScalarSTLC
