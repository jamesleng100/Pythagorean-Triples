import Pythagorean.FiniteDelay
import Pythagorean.FinitePowers
import Pythagorean.AxisClosure

/-!
# Strictness of the Frobenius filtration at positive transcendence rank

A transcendence basis element does not have a p-th root in the rational
function field, by the degrees of a numerator and denominator. A common
power of the finitely many original generators becomes separable over
the rational function field. That suffices for strictness at every step.
-/

noncomputable section

namespace Pythagorean.Faces

open Set Polynomial

variable {E : Type} [Field E] {L k : Subfield E} {S : Set E} {t x : E}

theorem no_transcendental_root (ht : Transcendental L t) (hx : x ∈ hull L {t})
    {p : ℕ} (hp : p.Prime) : x^p ≠ t := by
  intro he
  obtain ⟨f,g,hg⟩ := (IntermediateField.mem_adjoin_simple_iff L x).mp hx
  have ht' : t ≠ 0 := by
    intro h
    apply ht
    rw [h]
    exact mem_constants.mp (constants L).zero_mem
  rw [hg,div_pow] at he
  have hn : aeval t g ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero,div_zero] at he
    exact ht' he.symm
  have hg' : g ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hh : f^p = X*g^p := by
    apply (transcendental_iff_injective.mp ht)
    rw [map_pow,map_mul,aeval_X,map_pow]
    exact (div_eq_iff (pow_ne_zero p hn)).mp he
  have hd := congrArg natDegree hh
  rw [natDegree_pow,natDegree_X_mul (pow_ne_zero p hg'),natDegree_pow] at hd
  have hw : p ∣ p*g.natDegree + 1 := by rw [← hd]; exact dvd_mul_right p f.natDegree
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right (dvd_mul_right p g.natDegree)).mpr hw))

variable {p : ℕ} [Fact p.Prime] [CharP E p]

theorem imperfect_generated (hs : S.Finite) (hr : 0 < (geom k).eRk S) :
    ¬ sep (hull k S) ≤ powered p 1 (sep (hull k S)) := by
  intro h
  let B := sep (hull k S)
  obtain ⟨T,hT⟩ := (geom k).exists_isBasis S (subset_univ _)
  have ht : T.Nonempty := by
    by_contra hT'
    have hn := Set.not_nonempty_iff_eq_empty.mp hT'
    have he := rank_le_of_acl (B := k) (U := S) (V := T) hT.subset_closure
    rw [hn] at he
    exact hr.not_ge (by simpa using he)
  obtain ⟨t,h₁⟩ := ht
  let L := hull k (T \ {t})
  have hh : Transcendental L t := fun ha =>
    hT.indep.notMem_closure_sdiff_of_mem h₁ (mem_acl.mpr ha)
  have he : hull L {t} = hull k T := by
    rw [show L = hull k (T \ {t}) from rfl,hull_comp,sdiff_union_of_subset (singleton_subset_iff.mpr h₁)]
  have hu : S ⊆ constants (hull k T) := fun _ hx =>
    mem_constants.mpr (mem_acl.mp (hT.subset_closure hx))
  obtain ⟨j,hj⟩ := eventual_inclusion p hs base_le_hull hu
  have hv : ∀ j : ℕ, B ≤ powered p j B := by
    intro n
    induction n with
    | zero => rw [powered_zero]
    | succ n ih =>
      rw [powered_add]
      exact ih.trans (powered_mono h)
  have hb : B ≤ sep (hull k T) := (hv _).trans hj
  have hm : t ∈ B := le_sep _ (subset_hull (hT.subset h₁))
  obtain ⟨y,hy,hy'⟩ := Subfield.mem_map.mp (h hm)
  change y^(p^1) = t at hy'
  have ht' : t ∈ hull k T := subset_hull h₁
  have hy₁ : y ∈ hull k T :=
    pure_and_separable (p := p) ⟨1,by rw [hy']; exact ht'⟩ (hb hy)
  rw [pow_one] at hy'
  exact no_transcendental_root hh (he.symm.le hy₁) (Fact.out : p.Prime) hy'

theorem strict_powers (hs : S.Finite) (hr : 0 < (geom k).eRk S)
    {n m : ℕ} (hm : n < m) :
    ¬ powered p n (sep (hull k S)) ≤ powered p m (sep (hull k S)) := by
  intro h
  have ht := h.trans (powered_later (show n+1 ≤ m from hm))
  rw [powered_add] at ht
  exact imperfect_generated (p := p) hs hr (powered_cancel ht)

end Pythagorean.Faces

