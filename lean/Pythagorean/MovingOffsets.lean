import Pythagorean.FitDifference
import Pythagorean.FourProducts

/-!
# Resolving the six additive errors at each rotated sample
-/

noncomputable section

namespace Pythagorean.Gaussian

open Infinitesimal Slot

variable {l : ℕ} {U : D → ℝ}

def errorList (U : D → ℝ) (d : Fin l → ℝ) :=
  ∀ q r, ∃ i, U (q*r) - U q - U r = d i

theorem enumerate_errors (h : bounded U l) : ∃ d : Fin l → ℝ, errorList U d := by
  classical
  obtain ⟨B,hB,h⟩ := h
  have hh : Fintype.card ↥B ≤ l := by simpa using hB
  let e := (Fintype.equivFin ↥B).toEmbedding.trans (Fin.castLEEmb hh)
  refine ⟨Function.extend e (fun x : ↥B => x.val) (fun _ => 0),fun q r => ?_⟩
  let a : ↥B := ⟨_,h q r⟩
  exact ⟨e a,(e.injective.extend_apply (fun x : ↥B => x.val) (fun _ => (0:ℝ)) a).symm⟩

abbrev Choices (l : ℕ) := Fin 6 → Fin l

def offsets (p : ℕ) (U : D → ℝ) (a b : ℝ) (d : Fin l → ℝ) (j : Choices l) : Bool → ℝ
  | false => a + U (posNat 2) - U (posNat p) + d (j 0) + d (j 1) - d (j 2) - d (j 3)
  | true => b - U (posNat p) + d (j 4) - d (j 2) - d (j 5)

namespace Turn

variable {p : ℕ} (t : Turn p) {z : Lattice} {w : Param}

def linearValue (U : D → ℝ) (c : Bool → ℝ) (z : Lattice) (i : Bool) :=
  c i + U (t.input (slot i false) z) + U (t.input (slot i true) z)

theorem expand_ratio {d : Fin l → ℝ} (hd : errorList U d) (a b : ℝ)
    (hw : location w = t.apply z) :
    ∃ j : Choices l,
      a + U (legOne w) = t.linearValue U (offsets p U a b d j) z false - U (radius z) ∧
      b + U (legTwo w) = t.linearValue U (offsets p U a b d j) z true - U (radius z) := by
  obtain ⟨h₁,h₂,h₃⟩ := t.shape_product hw
  obtain ⟨i₀,h₀⟩ := hd (posNat 2) (t.input x z)
  obtain ⟨i₁,ha⟩ := hd (posNat 2 * t.input x z) (t.input y z)
  obtain ⟨i₂,hb⟩ := hd (posNat p) (radius z)
  obtain ⟨i₃,hc⟩ := hd (legOne w) (posNat w.third)
  obtain ⟨i₄,hd'⟩ := hd (t.input minus z) (t.input plus z)
  obtain ⟨i₅,he⟩ := hd (legTwo w) (posNat w.third)
  rw [show legOne w * posNat w.third = posNat w.first by rw [legOne,div_mul_cancel],
    h₁,h₃] at hc
  rw [show legTwo w * posNat w.third = posNat w.second by rw [legTwo,div_mul_cancel],
    h₂,h₃] at he
  refine ⟨![i₀,i₁,i₂,i₃,i₄,i₅],?_,?_⟩
  · change a + U (legOne w) = a + U (posNat 2) - U (posNat p) + d i₀ + d i₁ - d i₂ - d i₃ +
      U (t.input x z) + U (t.input y z) - U (radius z)
    linarith
  · change b + U (legTwo w) = b - U (posNat p) + d i₄ - d i₂ - d i₅ +
      U (t.input minus z) + U (t.input plus z) - U (radius z)
    linarith

end Turn

end Pythagorean.Gaussian

