module

public import ScalarSTLC.Approximation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §2, logarithmic profile, with s = (log X)/2 so all powers are integers.
A and B are the positive and negative *durations per unit s*. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Profile
open Scaled Real

def Xs (s : ℝ) := exp s ^ 2
def C (s : ℝ) := -(16+12*s) / exp s ^ 5
def Φ (s : ℝ) := (56+24*s) / exp s
def Ys (s : ℝ) := Φ s + C s ^ 2 / 4
def B (s : ℝ) := (34+30*s) / exp s ^ 7
def A (s : ℝ) := 2*Xs s + B s

def cost (s : ℝ) := A s * q (Xs s) (C s) (Ys s)^2
def clockRate (s : ℝ) := A s+B s
def total (s : ℝ) := P₀ + ∫ r in (0:ℝ)..s, cost r
def time (s : ℝ) := 9 + ∫ r in (0:ℝ)..s, clockRate r
def curve (s : ℝ) : Record := (Xs s, C s, Ys s, total s, time s)

lemma posX (s : ℝ) : 0 < Xs s := by unfold Xs; positivity

lemma rate_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ A s ∧ 0 ≤ B s := by
  unfold A B Xs
  constructor <;> positivity

lemma smoothB : ContDiff ℝ 1 B := by
  unfold B
  fun_prop (disch := intros; positivity)

lemma smoothA : ContDiff ℝ 1 A := by
  have hb := smoothB
  unfold A Xs
  fun_prop

lemma cost_cont : Continuous cost := by
  have ha := smoothA.continuous
  unfold cost q Ys Φ C Xs
  fun_prop (disch := intros; positivity)

lemma clock_cont : Continuous clockRate := smoothA.continuous.add smoothB.continuous

lemma X_deriv (s : ℝ) : HasDerivAt Xs (2*Xs s) s := by
  exact ((hasDerivAt_exp s).pow 2).congr_deriv (by norm_num [Xs]; ring)

lemma C_deriv (s : ℝ) : HasDerivAt C (2*B s*Xs s) s := by
  have hd := ((((hasDerivAt_id' s).const_mul 12).const_add 16).neg).div
    ((hasDerivAt_exp s).pow 5) (by simp [exp_ne_zero])
  apply hd.congr_deriv
  norm_num [Xs,B]
  field_simp
  ring

lemma Φ_deriv (s : ℝ) : HasDerivAt Φ (2*Xs s*Xs s*C s) s := by
  have hd := (((hasDerivAt_id' s).const_mul 24).const_add 56).div
    (hasDerivAt_exp s) (exp_ne_zero s)
  apply hd.congr_deriv
  norm_num [Xs,C]
  field_simp
  ring

lemma Y_deriv (s : ℝ) : HasDerivAt Ys (A s*Xs s*C s) s := by
  apply ((Φ_deriv s).fun_add (((C_deriv s).pow 2).div_const 4)).congr_deriv
  norm_num [A]
  ring

lemma primitive {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun s => a + ∫ r in (0:ℝ)..s, f r) (f t) t :=
  (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt).const_add a

lemma curve_deriv (s : ℝ) :
    HasDerivAt curve (rate (A s) (B s) (curve s)) s := by
  have hx : HasDerivAt Xs (A s-B s) s := by simpa [A] using X_deriv s
  exact hx.prodMk ((C_deriv s).prodMk ((Y_deriv s).prodMk
    ((primitive cost_cont P₀ s).prodMk (primitive clock_cont 9 s))))

lemma curve_start : curve 0 ∈ words := by
  change Witness (Xs 0) (C 0) (Ys 0) (total 0) (time 0)
  norm_num [Xs,C,Ys,Φ,total,time]
  exact start

theorem curve_closure {L : ℝ} (hL : 0 ≤ L) : curve L ∈ closure words :=
  approximate hL smoothA smoothB (fun _ ht => rate_nonneg ht.1) curve_start curve_deriv

/-- Cancellation of the logarithmic part in the square. -/
lemma cancel (s : ℝ) :
    q (Xs s) (C s) (Ys s) = 24 / exp s + C s ^ 2 / 4 := by
  unfold q Xs Ys Φ C
  field_simp
  ring

end Profile
end ScalarSTLC
