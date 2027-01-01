import Pythagorean.CountingRows
import Pythagorean.TransitionFormula

/-!
# Conditional factorization of two entries in a labelled row
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

variable [Nonempty A.X]

namespace Kind

variable (k : Kind A P)


open scoped ComplexConjugate

theorem row_label (i : Position) (n : ℕ) :
    Measurable[rowBase A P i,inferInstance] ((k.rowEntries i).read n) :=
  ((k.F.covers Components.Order.natural).1 n).comp (Measurable.of_comap_le le_rfl)

theorem known_fresh {X I : Type} [m : MeasurableSpace X] [MeasurableSpace I]
    [StandardBorelSpace I] (r : ℕ → X → I) (hr : ∀ j, Measurable (r j))
    (n : ℕ) {p : X → Prop} (ht : MeasurableSet {x | p x}) :
    MeasurableSet {x | p x ∧ ∀ j, j < n → r j x ≠ r n x} :=
  ht.inter (all_meas fun j => imp_meas (MeasurableSet.const (j < n))
    (measurableSet_eq_fun (hr j) (hr n)).compl)

theorem row_event (i : Position) (n : ℕ) :
    MeasurableSet[rowBase A P i] ((k.rowEntries i).domain n) := by
  have hh : Measurable[rowBase A P i,A.Q P] (row i) := Measurable.of_comap_le le_rfl
  exact known_fresh (m := rowBase A P i) (k.rowEntries i).read (k.row_label i) n
    (k.match_meas (n := rowBase A P i) hh (k.row_label i n))

abbrev dataPair (u v : Cross.Space k.ζ) :=
  coeff (project (A := A) .first) (project (A := A) .second) u v

abbrev initial (i : Position) (u v : Cross.Space k.ζ) :=
  k.dataPair u v ∘ Prod.map (row i) id

abbrev transported (i j : Position) (u v : Cross.Space k.ζ) :=
  k.initial j u v ∘ (fun w : Three (Three A.X) × Tuple => (w.1,k.follow i j w.1 w.2))

variable {d : Three A.X} (h : Good A P d) (b : k.CompatibleLaw (column A P d))
  (i j : Position) (u v : Cross.Space k.ζ)

set_option maxHeartbeats 1000000 in
theorem row_average (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P)
    (hq : ∀ᵐ w ∂h.matrixLaw, k.Square w) :
    ∀ᵐ w ∂h.matrixLaw, ∀ t, k.matched (row i w) t →
      (∫ z, k.transported i j u v (z,t) ∂conditional h.matrixLaw (rowBase_le A P i) w) =
        k.initial i (b.op i j u) (b.op i j v) (w,t) := by
  have h₁ := (Position.first.marginal (h.system.triple P)).quasiMeasurePreserving.ae
    (b.op_average i j u)
  have h₂ := (Position.second.marginal (h.system.triple P)).quasiMeasurePreserving.ae
    (b.op_average i j v)
  filter_upwards [h.double_posterior hs hp hc i,hq,h₁,h₂] with w hw hg ha hb t ht
  let f := fun y => u (k.send i j (Position.first.view t) y)
  let g := fun y => v (k.send i j (Position.second.view t) y)
  have hf : Measurable f := (Lp.stronglyMeasurable u).measurable.comp (k.send_meas _ _ _)
  have hg' : Measurable g := (Lp.stronglyMeasurable v).measurable.comp (k.send_meas _ _ _)
  have hm : Measurable (fun p : Three A.X × Three A.X => conj (f p.1) * g p.2) :=
    (Complex.continuous_conj.measurable.comp (hf.comp measurable_fst)).mul (hg'.comp measurable_snd)
  have he (z : Three (Three A.X)) : k.transported i j u v (z,t) =
      conj (f (left z)) * g (mid z) := by
    change conj (u (input j (left z),Position.first.view (k.follow i j z t))) *
      v (input j (mid z),Position.second.view (k.follow i j z t)) = _
    rw [follow_cell,follow_cell]
    rfl
  simp_rw [he]
  refine (Enumeration.transfer_integral hw hm.aestronglyMeasurable).trans ?_
  rw [integral_prod_mul (fun y => conj (f y)) g,integral_conj]
  exact congrArg₂ (· * ·) (congrArg (fun z : ℂ => conj z)
    (ha _ (hg.present ht .first)).symm) (hb _ (hg.present ht .second)).symm

end Kind
end Pythagorean.Codes

