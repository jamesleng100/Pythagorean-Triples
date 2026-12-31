import Pythagorean.ThawSite

/-!
# Which coordinates do the functions omit after freezing?
-/

noncomputable section

namespace Pythagorean.Faces.Site

open Set Function

variable {d s r : ℕ} {K : Type} [Field K] {η : D →* Kˣ}
    {w : Presentation (Variables d) K η} {D e : ℤ} {j : Fin r} {z : Fin d → Fin 3}
    {t : DirectionsAt (Fin d)} {x y : Tuple (Variables d)}
    {a : Tuple (Frozen s j z)}

theorem restoreStep_fixed (hx : x none = y none) :
    restoreStep e a x = restoreStep e a y := by
  funext l
  simp only [restoreStep,hx]

theorem restoreVec_fixed {i : Fin d} (hx : x (some i) = y (some i)) :
    restoreVec D t a x i = restoreVec D t a y i := by
  simp only [restoreVec,hx]

theorem change_thaw (D e : ℤ) (t : DirectionsAt (Fin d)) (N : ℕ)
    (a : Tuple (Frozen s j z)) (i : Fin d) (hx : ∀ k, k ≠ some i → x k = y k) :
    changes i (N,thaw D e t j z a x) (N,thaw D e t j z a y) :=
  ⟨rfl,rfl,restoreStep_fixed (hx none (by simp)),fun k hk =>
    restoreVec_fixed (hx (some k) (fun h => hk (Option.some.inj h)))⟩

omit [Field K] in
theorem missing_thaw (D e : ℤ) (t : DirectionsAt (Fin d)) (a : ℕ → Tuple (Frozen s j z))
    {f : Sample (Site d s r) → K} (hf : f ∈ Missing changes K) :
    f ∘ unpack (thaw D e t j z) a ∈ Sides d K := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i,fun n _ _ hx => hi _ _ (change_thaw D e t n (a n) i hx)⟩

theorem travel_fixed (v : GridIndex d) (i : Fin d) (hx : x (some i) = y (some i)) :
    travel D v (thaw D e t j z a x) i = travel D v (thaw D e t j z a y) i := by
  have he : vec (thaw D e t j z a x) i = vec (thaw D e t j z a y) i :=
    restoreVec_fixed hx
  rw [travel,travel,he]

theorem top_thaw (D e : ℤ) (t : DirectionsAt (Fin d)) (a : ℕ → Tuple (Frozen s j z))
    (v : GridIndex d) (l : Fin r) (f : w.topList) :
    Omits none (inputs w (shifted (fixed e) (shifts D v) l) f ∘ unpack (thaw D e t j z) a) := by
  intro N x y hx
  apply omit_row (w.top_omits f.property)
  · rfl
  rintro (_|i) hi
  · exact (hi rfl).elim
  exact congrArg (fun u => a N (.inl (.inl (some i))) + u)
    (travel_fixed v i (hx (some i) hi))

theorem outputs_thaw (η : Pythagorean.D →* Kˣ) (D e : ℤ) (t : DirectionsAt (Fin d))
    (a : ℕ → Tuple (Frozen s j z)) (v : GridIndex d) (l : Fin r) (hl : l ≠ j) :
    Omits none (outputs η (shifted (fixed e) (shifts D v)) l ∘ unpack (thaw D e t j z) a) := by
  intro N x y hx
  apply congrArg (sumValue η)
  apply Prod.ext
  · rfl
  funext k
  cases k with
  | none =>
    change e * (a N (.inl (.inl none)) + restoreStep e (a N) x l) -
        (∑ i, a N (.inl (.inl (some i)))) =
      e * (a N (.inl (.inl none)) + restoreStep e (a N) y l) -
        (∑ i, a N (.inl (.inl (some i))))
    rw [restoreStep,dif_neg hl,restoreStep,dif_neg hl]
  | some i =>
    exact congrArg (fun u => a N (.inl (.inl (some i))) + u)
      (travel_fixed v i (hx (some i) (by simp)))

end Pythagorean.Faces.Site

