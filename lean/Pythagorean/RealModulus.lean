import Pythagorean.BoundedScalar
import Pythagorean.BoundedOnEvent

/-!
# Escape of the real logarithmic coordinate
-/

noncomputable section

namespace Pythagorean.Commuting

open Bohr Labels Set Filter

variable {ι : Type} {u : ι → Weights} {P : Ultrafilter ι}
  {E : Set Param} {f : D → ℂˣ} {a b c : ℂ} {U : D → ℝ} {C : ℝ}

structure Drift (f : D → ℂˣ) (U : D → ℝ) (C : ℝ) : Prop where
  add : ∀ q r, U (q*r) = U q + U r
  pos : 0 ≤ C
  close : ∀ q, |U q - logSize (f q)| ≤ C

theorem logarithm (h : FiniteDefect f) : ∃ U C, Drift f U C := by
  obtain ⟨B,hb⟩ := h
  let C := ∑ x ∈ B, |logSize x|
  have hc : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have he (q r) : |logSize (f (q*r)) - logSize (f q) - logSize (f r)| ≤ C := by
    obtain ⟨d,hd,hh⟩ := hb q r
    rw [hh,logSize_mul,logSize_mul]
    rw [show logSize (f q) + logSize (f r) + logSize d - logSize (f q) - logSize (f r) =
      logSize d by ring]
    exact Finset.single_le_sum (f := fun x => |logSize x|) (fun _ _ => abs_nonneg _) hd
  obtain ⟨U,hU,hc'⟩ := homogenize (f := fun q => logSize (f q)) hc he
  exact ⟨U,C,hU,hc,hc'⟩

theorem Row.nonzero_drift (h : Row f E a b c) (ha : a ≠ 0)
    (ht : RotationTest u P) (hd : FiniteDefect f) (he : ¬ Rare u P E)
    (hi : (range f).Infinite) (hu : Drift f U C) : ∃ q, U q ≠ 0 := by
  by_contra! hn
  have hb (q) : |logSize (f q)| ≤ C := by
    simpa only [hn,zero_sub,abs_neg] using hu.close q
  exact hi (h.finite_of_bounded ha (C := C) (fun _ _ => ⟨hb _,hb _⟩) ht hd he)

theorem Drift.rare (h : Drift f U C) (hn : ∃ q, U q ≠ 0)
    {r : Param → D} (ht : CompactTest u P r) (K : ℝ) :
    Rare u P {p | |U (r p)| ≤ K} := by
  by_contra he
  obtain ⟨q,hq⟩ := hn
  exact hq (ht.real_hom he U h.add (abs_nonneg K)
    (fun _ hp => le_trans hp (le_abs_self _)) q)

theorem Drift.first_escape (h : Drift f U C) (hn : ∃ q, U q ≠ 0)
    (ht : RotationTest u P) (K : ℝ) :
    Rare u P {p | |logSize (f (legOne p))| ≤ K} := by
  apply (h.rare hn ht.first (C+K)).mono
  intro p hp
  have he := abs_add_le (U (legOne p)-logSize (f (legOne p))) (logSize (f (legOne p)))
  rw [sub_add_cancel] at he
  exact he.trans (add_le_add (h.close _) hp)

theorem Drift.ratio_escape (h : Drift f U C) (hn : ∃ q, U q ≠ 0)
    (ht : RotationTest u P) (K : ℝ) :
    Rare u P {p | |logSize (f (legOne p)) - logSize (f (legTwo p))| ≤ K} := by
  apply (h.rare hn ht.ratio (C+C+K)).mono
  intro p hp
  have he : U (legRatio p) = U (legOne p) - U (legTwo p) := by
    rw [eq_sub_iff_add_eq,← h.add,legRatio,← legOne_div_legTwo,div_mul_cancel]
  change |U (legRatio p)| ≤ _
  rw [he,abs_le]
  have h₁ := abs_le.mp (h.close (legOne p))
  have h₂ := abs_le.mp (h.close (legTwo p))
  have h₃ := abs_le.mp (show |logSize (f (legOne p)) - logSize (f (legTwo p))| ≤ K from hp)
  constructor <;> linarith

end Pythagorean.Commuting

