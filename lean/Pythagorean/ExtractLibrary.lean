import Pythagorean.ExtractCover
import Pythagorean.ExtractFibre
import Pythagorean.ExtractSample
import Pythagorean.CodeSpan

/-!
# The global family covers every exact line and has orthogonal distinct members on each fibre
-/

noncomputable section

namespace Pythagorean.Codes

open Components Cross MeasureTheory ProbabilityTheory Filter Sating Successive TopologicalSpace
open scoped ENNReal

variable {A : System} {P : Ultrafilter Five}

open Lines Extraction
open scoped InnerProductSpace InnerProduct ComplexConjugate

variable [Nonempty A.X]

namespace Library

variable (l : Library A P)

abbrev Types := l.F.types l.L

instance countable_types : Countable l.Types := (l.F.types_countable l.lists).to_subtype

abbrev Index := Σ τ : l.Types, (l.covers τ).I

instance countable_index : Countable l.Index := by unfold Index; infer_instance

abbrev sec (i : l.Index) := (l.covers i.1).s i.2
abbrev pieces (i : l.Index) := (l.sec i).piece

theorem sound : ∀ᵐ x ∂A.μ, ∀ i : l.Index, x ∈ (l.pieces i).S →
    l.F.layer i.1.val x ((l.sec i).name x) := by
  filter_upwards [ae_all_iff.mpr (fun τ => (l.covers τ).sound)] with x hx i hi
  exact hx i.1 i.2 hi

theorem full (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ x ∂A.μ, ∀ c, l.F.common x c →
      ∃ i : l.Index, x ∈ (l.pieces i).S ∧ (l.pieces i).line x = vector (state A x) c := by
  filter_upwards [l.F.common_types hs hp hc l.lists,ae_all_iff.mpr fun τ => (l.covers τ).full,
    ae_all_iff.mpr fun i => (l.sec i).known_line] with x hx hy hz c h
  let τ : l.Types := ⟨_,(hx c h).2⟩
  obtain ⟨j,he,hh⟩ := hy τ c ⟨h,rfl⟩
  exact ⟨⟨τ,j⟩,he,(hz ⟨τ,j⟩).trans (congrArg (vector (state A x)) hh)⟩

theorem compatible (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    Extraction.Compatible l.pieces := by
  filter_upwards [l.sound,l.F.common_separated hs hp hc,ae_all_iff.mpr fun i => (l.sec i).known_line]
    with x hx hy hz i j hi hj
  change UnitMultiple ((l.sec i).piece.line x) ((l.sec j).piece.line x) ∨
    ⟪(l.sec i).piece.line x,(l.sec j).piece.line x⟫_ℂ = 0
  rw [hz i,hz j]
  rcases hy _ _ (hx i hi).1 (hx j hj).1 with he|he
  · rw [he]
    exact Or.inl ⟨1,by rw [Circle.coe_one,one_smul]⟩
  rw [form_eq (vector_ae _ _) (vector_ae _ _)] at he
  exact Or.inr he

theorem on_joining (hs : Cube.Structure) (hp : (P : Filter Five) ≤ five) (hc : A.Sated P) :
    ∀ᵐ y ∂(A.triple P).law, ∀ g : A.X → Circle, ∀ e : Exact (fibre A P y) middle g,
      ∃ i : l.Index, mid y ∈ (l.pieces i).S ∧
        UnitMultiple (circ (state A (mid y)) e.meas) ((l.pieces i).line (mid y)) := by
  filter_upwards [regular_fibre A hs hp,l.F.position_iff hs hp hc l.lists,
    (A.triple P).snd.quasiMeasurePreserving.ae (l.full hs hp hc)] with y hy ht hv g e
  obtain ⟨t,he,hu⟩ := legal_of_exact hy e
  have hmid : middle.i.view y = mid y := by
    simp only [Extraction.middle,Components.Order.first,Components.Order.natural,Position.view]
  have hh := ((ht middle t.1).mp ⟨he.1,he.matched.exact_first⟩).1
  rw [hmid] at hh hu
  obtain ⟨i,hi,hv'⟩ := hv t.1 hh
  exact ⟨i,hi,by rw [hv']; exact hu.symm⟩

end Library

end Pythagorean.Codes

