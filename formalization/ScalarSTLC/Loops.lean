module

public import ScalarSTLC.ProfileBounds

/-! Opposite loop heights and every intermediate height, using only finite
words. The strict inequalities select a word before the return and reflection. -/
@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace ScalarSTLC

namespace Loops
open Scaled Leg

def attainable (T z : ℝ) : Prop :=
  ∃ d : ℝ, d < T/2 ∧ Run d 0 (vec 0 0 0 z)

theorem negative {T : ℝ} (hT : 0 < T) :
    ∃ m < (0:ℝ), ∀ z ∈ Icc m 0, attainable T z := by
  obtain ⟨b,⟨x,c,y,p,t⟩,hb,hw,hg⟩ := Profile.finite_good hT
  change Witness x c y p t at hw
  change 0 < x ∧ 2*(b*(t+x)) < T/2 ∧ p < b^2*(y^2*x^3/3) at hg
  obtain ⟨j,hj,hloop⟩ := hw.close hg.1.le
  have ht : 0 ≤ t+x := by
    have h := (hloop 1 (by norm_num)).duration
    linarith
  let H := fun s : ℝ => 2*(s^9*p-s^11*j)
  have hn : H b < 0 := by
    have h := hg.2.2.trans_le (mul_le_mul_of_nonneg_left hj (sq_nonneg b))
    have h' := mul_lt_mul_of_pos_left h (by positivity : 0 < b^9)
    unfold H
    linarith only [h']
  have hc : Continuous H := by unfold H; fun_prop
  have h₀ : H 0 = 0 := by simp [H]
  refine ⟨H b,hn,?_⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc' hb.le hc.continuousOn
    (show z ∈ Icc (H b) (H 0) by rwa [h₀])
  exact ⟨_,lt_of_le_of_lt (by gcongr; exact hs.2) hg.2.1,hloop s hs.1⟩

def posHeight (h : ℝ) := 4*h^9/3 - 4*h^11/105

theorem positive_word {h : ℝ} (hh : 0 ≤ h) :
    Run (4*h) 0 (vec 0 0 0 (posHeight h)) := by
  have hn : -h ≤ 0 := neg_nonpos.mpr hh
  have a : Run h 0 (vec (-h) (-h^2) 0 0) := by
    apply (Run.down 0 0 0 hn).cast (by ring)
    · simp [fall]
    · unfold fall; ring_nf
  have b := Run.rise_to hn (-h^2) 0 0
  apply (a.trans b).double.cast (by ring) rfl
  unfold posHeight gainUp ΔP ΔJ P J
  ring_nf

theorem positive {T : ℝ} (hT : 0 < T) :
    ∃ m > (0:ℝ), ∀ z ∈ Icc 0 m, attainable T z := by
  let b := min 1 (T/16)
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b ≤ 1 := min_le_left _ _
  have hbt : b ≤ T/16 := min_le_right _ _
  have hp : 0 < posHeight b := by
    have h₁ : b^2 ≤ 1 := pow_le_one₀ hb.le hb₁
    have h₂ := mul_le_of_le_one_right (pow_nonneg hb.le 9) h₁
    unfold posHeight
    linarith only [h₂,pow_pos hb 9]
  have hc : Continuous posHeight := by unfold posHeight; fun_prop
  have h₀ : posHeight 0 = 0 := by simp [posHeight]
  refine ⟨_,hp,?_⟩
  intro z hz
  obtain ⟨s,hs,rfl⟩ := intermediate_value_Icc hb.le hc.continuousOn
    (show z ∈ Icc (posHeight 0) (posHeight b) by rwa [h₀])
  exact ⟨4*s,by linarith [hs.2],positive_word hs.1⟩

theorem interval {T : ℝ} (hT : 0 < T) :
    ∃ ρ > (0:ℝ), ∀ z : ℝ, |z| < ρ → attainable T z := by
  obtain ⟨a,ha,hn⟩ := negative hT
  obtain ⟨b,hb,hp⟩ := positive hT
  refine ⟨min (-a) b, lt_min (neg_pos.mpr ha) hb, ?_⟩
  intro z hz
  rcases le_total z 0 with h|h
  · exact hn z ⟨by linarith [(lt_min_iff.mp hz).1, neg_le_abs z],h⟩
  · exact hp z ⟨h,(le_abs_self z).trans (lt_min_iff.mp hz).2.le⟩

end Loops
end ScalarSTLC
