import Pythagorean.ArithRelation

/-!
# Homogenizing a real-valued map of bounded additive defect

A common ultralimit of the quotients on powers suffices. It stays
uniformly close to the original map and is exactly additive.
-/

noncomputable section

namespace Pythagorean.Labels

open Filter Set
open scoped Topology

variable {f : D → ℝ} {C : ℝ}

theorem power_bound (hc : 0 ≤ C) (h : ∀ q r, |f (q*r) - f q - f r| ≤ C)
    (q : D) (n : ℕ) : |f (q^(n+1)) - (n+1:ℕ) * f q| ≤ (n+1:ℕ) * C := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    rw [pow_succ q (n+1)]
    have hh := (abs_add_le (f (q^(n+1)*q) - f (q^(n+1)) - f q)
      (f (q^(n+1)) - (n+1:ℕ) * f q)).trans (add_le_add (h _ _) ih)
    rw [show (f (q^(n+1)*q) - f (q^(n+1)) - f q) + (f (q^(n+1)) - (n+1:ℕ) * f q) =
      f (q^(n+1)*q) - (n+1+1:ℕ) * f q by push_cast; ring] at hh
    have e : C + ((n+1:ℕ):ℝ) * C = ((n+1+1:ℕ):ℝ) * C := by push_cast; ring
    rw [e] at hh
    exact hh

theorem homogenize (hc : 0 ≤ C) (h : ∀ q r, |f (q*r) - f q - f r| ≤ C) :
    ∃ U : D → ℝ, (∀ q r, U (q*r) = U q + U r) ∧ ∀ q, |U q - f q| ≤ C := by
  let P := Ultrafilter.of (atTop : Filter ℕ)
  let a := fun q (n : ℕ) => f (q^(n+1)) / ((n+1:ℕ):ℝ)
  have hp (n : ℕ) : 0 < ((n+1:ℕ):ℝ) := by positivity
  have hb (q) (n) : a q n ∈ Icc (f q-C) (f q+C) := by
    have hh := abs_le.mp (power_bound hc h q n)
    exact ⟨(le_div_iff₀ (hp n)).mpr (by nlinarith),
      (div_le_iff₀ (hp n)).mpr (by nlinarith)⟩
  have hl (q) : ∃ x ∈ Icc (f q-C) (f q+C), Tendsto (a q) P (𝓝 x) :=
    isCompact_Icc.ultrafilter_le_nhds (P.map (a q)) (le_principal_iff.mpr (show ∀ᶠ n in (P : Filter ℕ),
      a q n ∈ Icc (f q-C) (f q+C) from Eventually.of_forall (hb q)))
  choose U hU ht using hl
  refine ⟨U,?_,fun q => abs_le.mpr ⟨by linarith [(hU q).1],by linarith [(hU q).2]⟩⟩
  intro q r
  have hlim : Tendsto (fun n : ℕ => C / ((n+1:ℕ):ℝ)) P (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop.comp
      (tendsto_add_atTop_nat 1)).mono_left (Ultrafilter.of_le _))
  have hh (n) : |a (q*r) n - a q n - a r n| ≤ C / ((n+1:ℕ):ℝ) := by
    unfold a
    rw [mul_pow,← sub_div,← sub_div,abs_div,abs_of_pos (hp n)]
    exact div_le_div_of_nonneg_right (h _ _) (hp n).le
  have he := le_of_tendsto_of_tendsto' (((ht _).sub (ht q)).sub (ht r)).abs hlim hh
  linarith [abs_le.mp he]

end Pythagorean.Labels
