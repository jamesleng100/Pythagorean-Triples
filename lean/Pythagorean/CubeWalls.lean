import Pythagorean.CubeFence

/-!
# Cauchy–Schwarz directions for both box tests
-/

noncomputable section

namespace Pythagorean.Cube.Axis

open Gaussian

variable {M : ℕ} [Fact M.Prime] {a : Lattice} (u : Axis a)

theorem right_inverse (h : size u.w < M) :
    ∃ v : ZMod M →+ Plane M, ∀ t, project M u.w (v t) = t := by
  unfold size at h
  by_cases h₁ : u.w.1 = 0
  · have h₂ : u.w.2 ≠ 0 := by
      intro hz
      have hh := u.unit (Or.inl h₁)
      simp [size,h₁,hz] at hh
    exact ⟨direction M u.w (1,0),direction_fst (by simp [det,h₂])
      (by simp [det]; omega)⟩
  exact ⟨direction M u.w (0,1),direction_fst (by simp [det,h₁])
    (by simp [det]; omega)⟩

theorem fence_factors (h : size u.w < M) (N : ℕ) :
    Factors (project M u.w) 2 (u.fence N) := by
  obtain ⟨v,hv⟩ := u.right_inverse h
  unfold size at h
  have hx : Transverse (project M u.w) (fun x => side u.w.2 N x.1) := by
    by_cases hh : u.w.2 = 0
    · exact ⟨fun _ => side_bound _ _ _,v,hv,fun _ _ => by simp [side,hh]⟩
    simpa [project] using transverse_form (M := M) (a := u.w) (b := (1,0))
      (by simp [det,hh]) (by simp [det]; omega) (side u.w.2 N) (side_bound _ _)
  have hy : Transverse (project M u.w) (fun x => side u.w.1 N x.2) := by
    by_cases hh : u.w.1 = 0
    · exact ⟨fun _ => side_bound _ _ _,v,hv,fun _ _ => by simp [side,hh]⟩
    simpa [project] using transverse_form (M := M) (a := u.w) (b := (0,1))
      (by simp [det,hh]) (by simp [det]; omega) (side u.w.1 N) (side_bound _ _)
  exact Factors.cons hx (Factors.single hy)

end Pythagorean.Cube.Axis

