import Pythagorean.ProbeFamily

/-!
# Coordinates in the probe and shift constructions
-/

noncomputable section

namespace Pythagorean.Faces

abbrev Core (d s : ℕ) := Variables d ⊕ (Fin d × Fin s)
abbrev ExtraVars (d r : ℕ) := Fin r ⊕ (Fin d × Fin 3)
abbrev Site (d s r : ℕ) := Core d s ⊕ ExtraVars d r

variable {d s r : ℕ}

def decode (u : Sample (Core d s)) : Probe d s :=
  ⟨u.1,fun i => u.2 (.inl (some i)),u.2 (.inl none),fun i j => u.2 (.inr (i,j))⟩

variable {I X : Type} [Fintype I] {S : ℕ → X → Prop} {a b : X → ℤ}

theorem Grows.plus (ha : Grows S a) (hb : Grows S b) : Grows S (fun x => a x + b x) := by
  obtain ⟨c,hc⟩ := ha
  obtain ⟨e,he⟩ := hb
  refine ⟨c+e,fun N x hx => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hc N x hx) (he N x hx))

def inCube (I : Type) [Fintype I] (C : ℕ) := fun N x => x ∈ cube I C N

theorem Grows.coordinate (C : ℕ) (i : I) : Grows (inCube I C) (fun x => x i) := by
  refine ⟨C,fun N x hx => ?_⟩
  simpa only [Nat.cast_mul] using mem_cube.mp hx i


end Pythagorean.Faces

