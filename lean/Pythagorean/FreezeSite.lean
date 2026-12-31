import Pythagorean.ThawOmission

/-!
# Freezing a grid row and the output at a single live position
-/

noncomputable section

namespace Pythagorean.Faces.Site

open Set Function Filter

variable {d s r C : ℕ} {K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {D e : ℤ} {j : Fin r} {z u : Fin d → Fin 3}
    {t : DirectionsAt (Fin d)}
    {Q : Ultrafilter (Sample (Site d s r))}

theorem different_fixed (D e : ℤ) (t : DirectionsAt (Fin d))
    (a : Tuple (Frozen s j z)) (x y : Tuple (Variables d))
    {i : Fin d} (h : u i ≠ z i) :
    travel D (atGrid t u) (thaw D e t j z a x) i =
    travel D (atGrid t u) (thaw D e t j z a y) i := by
  refine congrArg (D * ·) ?_
  exact restore_other h (directionMap (t i)) (fun l => a (.inr (.inr ⟨i,l⟩)))
    ((x (some i) - a (.inl (.inl (some i)))) / D)
    ((y (some i) - a (.inl (.inl (some i)))) / D)

theorem other_thaw (D e : ℤ) (t : DirectionsAt (Fin d)) (a : ℕ → Tuple (Frozen s j z))
    {f : Sample (Site d s r) → K}
    (hf : f ∈ otherEntries w (gridRows (fixed e) (shifts D) t j) z) :
    f ∘ unpack (thaw D e t j z) a ∈ Sides d K := by
  obtain ⟨u,hu,g,rfl⟩ := hf
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  refine ⟨i,?_⟩
  intro N x y hx
  apply omit_row (w.top_omits g.property)
  · rfl
  rintro (_|k) hk
  · exact (hk rfl).elim
  refine congrArg (fun b => a N (.inl (.inl (some k))) + b) ?_
  by_cases he : k = i
  · subst k
    exact different_fixed D e t (a N) x y hi
  exact travel_fixed (atGrid t u) k (hx (some k) (fun h => he (Option.some.inj h)))

omit [Field K] in
theorem freeze_site (hq : (Q : Filter (Sample (Site d s r))) ≤ typical (Site d s r) C)
    (hD : D ≠ 0) (he : e ≠ 0) (ht : BasisDirections t)
    {S T : Set (Sample (Site d s r) → K)}
    (hs : ∀ a f, f ∈ S → f ∘ unpack (thaw D e t j z) a ∈ Sides d K)
    (hu : ∀ a f, f ∈ T → Omits none (f ∘ unpack (thaw D e t j z) a)) :
    CanFreeze Q (gridRows (fixed e) (shifts D) t j z) S T := by
  obtain ⟨L,hL⟩ := row_bound (s := s) C D e (atGrid t z) j
  obtain ⟨M,hM⟩ := frozen_bound (s := s) C t j z
  exact freeze_from_coordinates (D := M) (L := L) hq
    (rowVars D e (atGrid t z) j) (thaw D e t j z)
    (fun N x hx => ⟨hL N x hx,_,hM N x hx,thaw_after_freeze hD he ht j z x⟩)
    (frozen_card s j z) hs hu

theorem freeze_grid (w : Presentation (Variables d) K η)
    (hq : (Q : Filter (Sample (Site d s r))) ≤ typical (Site d s r) C) (hD : D ≠ 0) (he : e ≠ 0)
    (ht : BasisDirections t) (j : Fin r) (z : Fin d → Fin 3) :
    CanFreeze Q (gridRows (fixed e) (shifts D) t j z)
      (Missing changes K ∪ otherEntries w (gridRows (fixed e) (shifts D) t j) z)
      (range (inputs w (gridRows (fixed e) (shifts D) t j z))) := by
  apply freeze_site hq hD he ht
  · rintro a f (hf|hf)
    · exact missing_thaw D e t a hf
    exact other_thaw D e t a hf
  rintro a _ ⟨f,rfl⟩
  exact top_thaw D e t a _ j f

theorem freeze_output (η : Pythagorean.D →* Kˣ)
    (hq : (Q : Filter (Sample (Site d s r))) ≤ typical (Site d s r) C) (hD : D ≠ 0) (he : e ≠ 0)
    {v : GridIndex d} (hv : Live v) (j : Fin r) :
    CanFreeze Q (shifted (fixed e) (shifts D v) j) (Missing changes K)
      (outputs η (shifted (fixed e) (shifts D v)) '' {j}ᶜ) := by
  obtain ⟨t,ht,ht'⟩ := complete_position hv
  have hh : atGrid t 0 = v := funext ht'
  subst v
  apply freeze_site (j := j) (z := 0) hq hD he ht
  · exact fun a _ hf => missing_thaw D e t a hf
  rintro a _ ⟨l,hl,rfl⟩
  exact outputs_thaw η D e t a _ l hl

end Pythagorean.Faces.Site

