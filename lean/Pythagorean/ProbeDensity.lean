import Pythagorean.ProbeEncoding
import Pythagorean.ProbeCorners

/-!
# A dense family with probes for every side
-/

noncomputable section

namespace Pythagorean.Faces

open Set Filter Function

variable {d s : ℕ} {K : Type} [Field K] {η : D →* Kˣ}

namespace Expand

theorem value_bound (C : ℕ) (i : Fin d) (j : Option (Fin s)) :
    Grows (inCube (Expanded d s) C) (fun x => valueAt i j (0,x)) := by
  have h := Grows.coordinate (I := Expanded d s) C (.inl (.inl (some i)))
  cases j with
  | none =>
    simpa only [valueAt,delta,Option.elim,old,decode,comp_apply,add_zero] using h
  | some l => exact h.plus (Grows.coordinate (I := Expanded d s) C (.inr l))

theorem record_bound (C : ℕ) (i : Fin d) (j : Option (Fin s)) (k : Core d s) :
    Grows (inCube (Expanded d s) C) (fun x => record i j x k) := by
  rcases k with (_|u)|⟨u,l⟩
  · exact Grows.coordinate (I := Expanded d s) C (.inl (.inl none))
  · by_cases hu : u = i
    · subst u
      simp only [record,recenter,place,update_self]
      exact value_bound C i j
    simp only [record,recenter,place,update_of_ne hu]
    exact Grows.coordinate (I := Expanded d s) C (.inl (.inl (some u)))
  by_cases hu : u = i
  · subst u
    simp only [record,recenter,update_self]
    exact value_bound C i _
  simp only [record,recenter,update_of_ne hu]
  exact Grows.coordinate (I := Expanded d s) C (.inl (.inr (u,l)))

theorem dense_record {A : Set (Sample (Expanded d s))} {C : ℕ} (ha : ¬ Thin C A)
    (i : Fin d) (j : Option (Fin s)) :
    ∃ L, ¬ Thin L (decode ⁻¹' (recenter i j '' A)) := by
  obtain ⟨L,hL⟩ := Grows.cube_bound (f := record i j) (record_bound C i j)
  refine ⟨L,large_image (D := C) ha (record i j) (spare i) hL ?_ (encode_injective i j) ?_ ?_⟩
  · exact fun _ _ hx => mem_cube.mpr fun l => mem_cube.mp hx (.inl (.inr (i,l)))
  · change Fintype.card (Core d s ⊕ Fin s) = _
    rw [Fintype.card_sum,add_comm]
  exact fun x hx => ⟨x,hx,(decode_relabel i j x).symm⟩

theorem dense_rows (h : GridShifts) (w : Presentation (Variables d) K η) (hs : s = w.S.ncard)
    (I : Finset (Fin d)) :
    ∃ (E : Set (Probe d s)) (C : ℕ), ¬ Thin C (decode ⁻¹' E) ∧ Probed w E I := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨{x | x.main ∈ w.E},w.C+1,?_,fun x hx => hx,?_,?_,?_⟩
    · have hh := GridShifts.enlarge h (Fin d × Fin s) w.large
      have hx : ∀ x : Sample (Core d s), (decode x).main = (x.1,x.2 ∘ Sum.inl) := by
        intro x
        apply Prod.ext
        · rfl
        funext k
        cases k <;> rfl
      simpa only [preimage_ofPred_eq,hx] using hh
    all_goals simp
  | @insert i I hi ih =>
    obtain ⟨E,C,hE,ho⟩ := ih
    obtain ⟨Q,hq,hc⟩ := corners h hE i
    obtain ⟨j,U,hu,hr⟩ := obtain_row hs ho hi hc
    obtain ⟨L,hL⟩ := dense_record (not_thin_of_mem hq hu) i j
    exact ⟨_,L,hL,hr⟩

end Expand

theorem dense_probes (h : GridShifts) (w : Presentation (Variables d) K η) :
    ∃ (s : ℕ) (E : Set (Probe d s)) (C : ℕ), ¬ Thin C (decode ⁻¹' E) ∧ ProbeFamily w E := by
  obtain ⟨E,C,he,hh⟩ := Expand.dense_rows h w rfl Finset.univ
  exact ⟨_,E,C,he,hh.full⟩

end Pythagorean.Faces

