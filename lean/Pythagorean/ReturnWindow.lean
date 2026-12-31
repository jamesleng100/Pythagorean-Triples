import Pythagorean.ReturnDefect

/-!
# A finite ambiguity in every projection having finite range

The list depends on the original map, not on the projection.
-/

noncomputable section

namespace Pythagorean.Bohr

open CompactCharacters Labels Filter Set

variable {I G H : Type} [CommGroup G] [CommGroup H] {f : D → G}

theorem Matches.eventually_eq {P : Ultrafilter I} {x : I → G} {b : G}
    (h : Matches P x b) (π : G →* H) (hp : (range fun i => π (x i)).Finite) :
    ∀ᶠ i in (P : Filter I), π (x i) = π b := by
  obtain ⟨c,hc⟩ := constant_eventually P _ hp
  have he : c = π b := by
    by_contra hn
    obtain ⟨χ,hχ⟩ := separate hn
    exact hχ (tendsto_nhds_unique (tendsto_const_nhds.congr'
      (hc.mono fun i hi => congrArg χ hi.symm)) (h (χ.comp π)))
  rwa [← he]

def Window (f : D → G) (B : Finset G) : Prop :=
  ∀ {H : Type} [CommGroup H] (π : G →* H), (range fun q => π (f q)).Finite →
    ∀ {J : Type} (U : Ultrafilter J) (q : D) (x y : J → D),
    AtOne U (fun i => x i / (q * y i)) → ∃ b ∈ B, ∀ᶠ i in (U : Filter J),
      π (f (x i)) = π (f q) * π (f (y i)) * π b

theorem return_window (hf : FiniteDefect f) : ∃ B, Window f B := by
  classical
  obtain ⟨C,hC,hc⟩ := returns_defect hf
  obtain ⟨L,hL⟩ := hf
  let B := Set.image2 (· * ·) (Set.image2 (· * ·) C (L : Set G)) (L : Set G)
  have hb : B.Finite := (hC.image2 (· * ·) L.finite_toSet).image2 _ L.finite_toSet
  refine ⟨hb.toFinset,?_⟩
  intro H _ π hp J U q x y h
  let z := fun i => x i / (q * y i)
  obtain ⟨c,hc',ht⟩ := hc U z h
  have he := ht.eventually_eq π (hp.subset fun _ ⟨i,hi⟩ => ⟨z i,hi⟩)
  have ha : ∀ᶠ i in (U : Filter J), ∃ a ∈ (L : Set G),
      f (q * y i) = f q * f (y i) * a :=
    Eventually.of_forall fun _ => hL _ _
  have hd : ∀ᶠ i in (U : Filter J), ∃ d ∈ (L : Set G),
      f ((q * y i) * z i) = f (q * y i) * f (z i) * d :=
    Eventually.of_forall fun _ => hL _ _
  obtain ⟨a,ha',ha⟩ := (U.eventually_exists_mem_iff L.finite_toSet).mp ha
  obtain ⟨d,hd',hd⟩ := (U.eventually_exists_mem_iff L.finite_toSet).mp hd
  refine ⟨c*a*d,hb.mem_toFinset.mpr ⟨_,⟨c,hc',a,ha',rfl⟩,d,hd',rfl⟩,?_⟩
  filter_upwards [ha,hd,he] with i h₁ h₂ h₃
  have hx : (q * y i) * z i = x i := by unfold z; rw [mul_comm,div_mul_cancel]
  rw [hx,h₁] at h₂
  rw [h₂]
  simp only [map_mul,h₃]
  ac_rfl

end Pythagorean.Bohr

