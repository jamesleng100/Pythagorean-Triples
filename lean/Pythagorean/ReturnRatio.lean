import Pythagorean.ProjectionBound

/-!
# Finite ambiguity for ratios at simultaneous returns
-/

noncomputable section

namespace Pythagorean.Bohr

open Labels Filter Set

variable {G I : Type} [CommGroup G] {f : D → G} {U : Ultrafilter I} {x y : I → G} {a b : G}

theorem Matches.div (hx : Matches U x a) (hy : Matches U y b) :
    Matches U (fun i => x i / y i) (a/b) := by
  intro χ
  simp only [map_div]
  exact (hx χ).div' (hy χ)

def RatioWindow (f : D → G) (B : Finset G) : Prop :=
  ∀ {J : Type} (U : Ultrafilter J) (q : D) (x y : J → D),
    AtOne U (fun i => x i / (q * y i)) → ∃ b ∈ B,
      Matches U (fun i => f (x i) / f (y i)) (f q * b)

theorem ratio_window (hf : FiniteDefect f) : ∃ B, RatioWindow f B := by
  classical
  obtain ⟨C,hC,hc⟩ := returns_defect hf
  obtain ⟨L,hL⟩ := hf
  let B := Set.image2 (· * ·) (Set.image2 (· * ·) C (L : Set G)) (L : Set G)
  have hb : B.Finite := (hC.image2 (· * ·) L.finite_toSet).image2 _ L.finite_toSet
  refine ⟨hb.toFinset,?_⟩
  intro J U q x y h
  let z := fun i => x i / (q * y i)
  obtain ⟨c,hc',ht⟩ := hc U z h
  have ha : ∀ᶠ i in (U : Filter J), ∃ a ∈ (L : Set G),
      f (q * y i) = f q * f (y i) * a :=
    Eventually.of_forall fun _ => hL _ _
  have hd : ∀ᶠ i in (U : Filter J), ∃ d ∈ (L : Set G),
      f ((q * y i) * z i) = f (q * y i) * f (z i) * d :=
    Eventually.of_forall fun _ => hL _ _
  obtain ⟨a,ha',ha⟩ := (U.eventually_exists_mem_iff L.finite_toSet).mp ha
  obtain ⟨d,hd',hd⟩ := (U.eventually_exists_mem_iff L.finite_toSet).mp hd
  refine ⟨c*a*d,hb.mem_toFinset.mpr ⟨_,⟨c,hc',a,ha',rfl⟩,d,hd',rfl⟩,fun χ => ?_⟩
  simp only [map_mul]
  apply (tendsto_const_nhds.mul (((ht χ).mul_const _).mul_const _)).congr'
  filter_upwards [ha,hd] with i h₁ h₂
  have hx : (q * y i) * z i = x i := by unfold z; rw [mul_comm,div_mul_cancel]
  rw [hx,h₁] at h₂
  rw [h₂,map_div,div_eq_mul_inv]
  simp only [map_mul]
  calc
    _ = χ (f q) * (χ (f (z i)) * χ a * χ d) * (χ (f (y i)) * (χ (f (y i)))⁻¹) :=
      by rw [mul_inv_cancel,mul_one]
    _ = _ := by ac_rfl

end Pythagorean.Bohr

