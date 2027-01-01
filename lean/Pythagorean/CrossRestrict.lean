import Pythagorean.CrossTile

/-!
# Intertwining and restriction of the rectangle identities
-/

noncomputable section

namespace Pythagorean.Cross

open MeasureTheory Filter Set TopologicalSpace ContinuousLinearMap
open scoped InnerProductSpace InnerProduct

variable {A B E H : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Reduces (V : Submodule ℂ B) (W : Submodule ℂ A) (L : B →L[ℂ] A) : Prop where
  forward : ∀ v ∈ V, L v ∈ W
  backward : ∀ v ∈ W, (L†) v ∈ V

variable {V : Submodule ℂ B} {W : Submodule ℂ A} {L : B →L[ℂ] A}

theorem Reduces.adjoint (h : Reduces V W L) : Reduces W V (L†) :=
  ⟨h.backward,by rw [adjoint_adjoint]; exact h.forward⟩

theorem Reduces.inf {V' : Submodule ℂ B} {W' : Submodule ℂ A}
    (h : Reduces V W L) (h' : Reduces V' W' L) : Reduces (V ⊓ V') (W ⊓ W') L :=
  ⟨fun v hv => ⟨h.forward v hv.1,h'.forward v hv.2⟩,
    fun w hw => ⟨h.backward w hw.1,h'.backward w hw.2⟩⟩

theorem Reduces.intertwine [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    (h : Reduces V W L) (v : B) :
    W.starProjection (L v) = L (V.starProjection v) := by
  refine W.eq_starProjection_of_mem_orthogonal
    (h.forward _ (V.orthogonalProjectionOnto v).property) ?_
  rw [← map_sub]
  refine (W.mem_orthogonal _).mpr fun w hw => ?_
  rw [← adjoint_inner_left]
  exact (V.mem_orthogonal _).mp (V.sub_starProjection_mem_orthogonal v) _ (h.backward w hw)

def compress (V : Submodule ℂ B) (W : Submodule ℂ A)
    [V.HasOrthogonalProjection] [W.HasOrthogonalProjection] (L : B →L[ℂ] A) : V →L[ℂ] W :=
  W.orthogonalProjectionOnto ∘L L ∘L V.subtypeL

variable [CompleteSpace V] [CompleteSpace W]

@[simp] theorem compress_adjoint (L : B →L[ℂ] A) :
    (compress V W L)† = compress W V (L†) := by
  simp only [compress,adjoint_comp,Submodule.adjoint_subtypeL,
    Submodule.adjoint_orthogonalProjectionOnto,comp_assoc]

theorem Reduces.compress_apply (h : Reduces V W L) (v : V) :
    (compress V W L v : A) = L v :=
  W.starProjection_eq_self_iff.mpr (h.forward _ v.property)

theorem Tile.compressed {G : H →L[ℂ] E} {K : E →L[ℂ] A} {N : H →L[ℂ] B}
    {J : Submodule ℂ H} {U : Submodule ℂ E} [CompleteSpace J] [CompleteSpace U]
    (t : Tile L G K N) (hl : Reduces V W L) (hg : Reduces J U G)
    (hk : Reduces U W K) (hn : Reduces J V N) :
    Tile (compress V W L) (compress J U G) (compress U W K) (compress J V N) := by
  constructor
  · intro v
    apply Subtype.ext
    rw [hl.compress_apply,hn.compress_apply,hk.compress_apply,hg.compress_apply,t.main]
  intro v
  apply Subtype.ext
  rw [compress_adjoint,compress_adjoint,hl.adjoint.compress_apply,hk.compress_apply,
    hn.compress_apply,hg.adjoint.compress_apply,t.dual]

end Pythagorean.Cross

