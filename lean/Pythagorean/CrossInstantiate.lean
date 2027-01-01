import Pythagorean.CrossSquare
import Pythagorean.CrossFibre
import Pythagorean.ComponentRecover

/-!
# Realizing a crossing on almost every square fibre

Both the row and the column laws use one and the same original
disintegration. Only the outer distribution of their parameters changes.
-/

noncomputable section

namespace Pythagorean.Components

open MeasureTheory Filter Relative Sating Successive

variable {A : System} {P : Ultrafilter Five} {x : Three A.X}

theorem all_distinct {X : Type} [MeasurableSpace X] {μ : Measure X}
    {p : X → Position → Position → Prop}
    (h : ∀ i j, i ≠ j → ∀ᵐ x ∂μ, p x i j) :
    ∀ᵐ x ∂μ, ∀ i j, i ≠ j → p x i j := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ hh => (hh hij).elim
  exact (h i j hij).mono fun _ hh _ => hh

abbrev state (A : System) := conditional A.μ A.closed.1

theorem regular_fibre (A : System) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) :
    ∀ᵐ t ∂(A.triple P).law, Pairs (fibre A P t) (fun i => state A (i.view t)) :=
  all_distinct fun _ _ hij => coordinates A hs hp hij

abbrev SquareLaws (A : System) (P : Ultrafilter Five)
    (ν : Measure (Three (Three A.X))) (t : Three (Three A.X)) :=
  Crossing ν (fun i => fibre A P (row i t)) (fun k => fibre A P (k.view t))
    (fun i k => state A (i.view (k.view t)))

namespace Good

variable (h : Good A P x)

theorem one_row (hsat : A.Sated P) (i : Position) :
    ∀ᵐ t ∂h.matrixLaw, MeasurePreserving (row i) (h.matrixFibre t) (fibre A P (row i t)) :=
  project_kernel (h.system.Q_le P) (A.Q_le P) ((h.project i).joining P)
    ((h.project i).enlarged P) (hsat.law (h.project i) none)

theorem square (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hsat : A.Sated P)
    (he : ∀ᵐ z ∂column A P x,
      conditional (column A P x) (fixed_le (μ := column A P x) (K := fibre A P)) z =
        fibre A P z)
    (hc : ∀ᵐ z ∂column A P x, Pairs (fibre A P z) (fun i => state A (i.view z))) :
    ∀ᵐ t ∂h.matrixLaw, SquareLaws A P (h.matrixFibre t) t := by
  have hr := regular_fibre A hs hp
  have hr' (i : Position) := ((h.project i).joining P).quasiMeasurePreserving.ae hr
  have hc' (k : Position) := (k.marginal (h.system.triple P)).quasiMeasurePreserving.ae hc
  have he' (k : Position) := (k.marginal (h.system.triple P)).quasiMeasurePreserving.ae he
  have hrows : ∀ᵐ t ∂h.matrixLaw, ∀ i j : Position, i ≠ j →
      MeasurePreserving (fun y => (row i y,row j y)) (h.matrixFibre t)
        ((fibre A P (row i t)).prod (fibre A P (row j t))) :=
    all_distinct fun _ _ hij => h.rows hs hsat hij
  have hcols : ∀ᵐ t ∂h.matrixLaw, Pairs (h.matrixFibre t) (fun k => fibre A P (k.view t)) := by
    refine all_distinct fun k l hkl => ?_
    filter_upwards [h.columns hs hp hkl,he' k,he' l] with t ht hk hl
    rw [← hk,← hl]
    exact ht
  have hmore : ∀ᵐ t ∂h.matrixLaw, ∀ i j : Position, i ≠ j → ∀ k l,
      PreservesLaw (h.matrixFibre t) (fibre A P (row i t)) (row i)
        (alongRow A.X j ⊔ acrossTwo (Three A.X) k l) (acrossTwo A.X k l) :=
    all_distinct fun _ _ hij => ae_all_iff.mpr fun k => ae_all_iff.mpr fun l =>
      h.two_columns_and_row hs hsat hij k l
  filter_upwards [ae_all_iff.mpr hr',ae_all_iff.mpr hc',hrows,hcols,
    ae_all_iff.mpr (h.one_row hsat),ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
      ae_all_iff.mpr (h.two_columns hsat i k),hmore] with t hr₁ hc₁ hr₂ hc₂ hm ht ha
  refine ⟨?_,hc₁,hr₂,hc₂,hm,ht,ha⟩
  intro i k l hkl
  have hh := hr₁ i k l hkl
  simp only [cell] at hh
  exact hh

end Good

theorem crossings (A : System) (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five)
    (hsat : A.Sated P) :
    ∀ᵐ x ∂(A.triple P).law, ∃ h : Good A P x,
      ∀ᵐ t ∂h.matrixLaw, SquareLaws A P (h.matrixFibre t) t := by
  have hi := invariants_le (action A P)
  have he := same_fibres (μ := (A.triple P).law) hi (A.Q_le P)
    (invariant_le hs (Q_closed A P))
  filter_upwards [good_components A hs hp,he,passes hi (regular_fibre A hs hp)] with x hx hh hc
  exact ⟨hx,hx.square hs hp hsat hh hc⟩

end Pythagorean.Components

