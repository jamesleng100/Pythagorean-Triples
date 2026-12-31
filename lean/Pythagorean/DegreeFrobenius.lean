import Pythagorean.StackedSamples

/-!
# A uniform algebraic degree bound gives a uniform exponent of inseparability

The bound by the degree itself suffices. Only the existence of
some uniform exponent will be needed.
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial

variable {E : Type} [Field E] {L B : Subfield E} {n : ℕ} {x : E}

theorem Bounded.algebraic (h : Bounded L x n) : IsAlgebraic L x := by
  obtain ⟨f,hf,_,he⟩ := h
  exact ⟨f,hf,he⟩

theorem Bounded.minimal (h : Bounded L x n) : (minpoly L x).natDegree ≤ n := by
  obtain ⟨f,hf,hh,he⟩ := h
  exact (natDegree_le_of_dvd (minpoly.dvd L x he) hf).trans hh

theorem Bounded.frobenius (p : ℕ) [Fact p.Prime] [CharP L p] (h : Bounded L x n) :
    IsSeparable L (x^(p^n)) := by
  have hi := (minpoly.irreducible h.algebraic.isIntegral)
  have hp : p.Prime := Fact.out
  obtain ⟨m,g,hg,he⟩ := exists_separable_of_irreducible p hi hp.ne_zero
  have ha : g.natDegree * p^m = (minpoly L x).natDegree := by
    rw [← natDegree_expand,he]
  have hb : 0 < g.natDegree := Nat.pos_of_ne_zero (by
    intro h₀
    rw [h₀,zero_mul] at ha
    exact hi.natDegree_pos.ne ha)
  have ht (d : ℕ) : d < p^d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ]
      exact lt_of_le_of_lt ih (by
        exact lt_mul_of_one_lt_right (by positivity) hp.one_lt)
  have hm : m ≤ n :=
    (ht m).le.trans
      ((Nat.le_mul_of_pos_left _ hb).trans (ha.le.trans h.minimal))
  have hh : IsSeparable L (x^(p^m)) := by
    apply hg.of_dvd
    apply minpoly.dvd
    rw [← expand_aeval,he,minpoly.aeval]
  rw [← Nat.add_sub_of_le hm,pow_add,pow_mul]
  exact mem_separableClosure_iff.mp
    ((separableClosure L E).pow_mem (mem_separableClosure_iff.mpr hh) _)

theorem Bounded.enlarge (h : Bounded L x n) (he : L ≤ B) : Bounded B x n := by
  obtain ⟨f,hf,hh,ha⟩ := h
  let i := Subfield.inclusion he
  refine ⟨f.map i,map_ne_zero hf,(natDegree_map_le.trans hh),?_⟩
  rw [aeval_def,eval₂_map]
  rw [aeval_def] at ha
  exact ha

end Pythagorean.Faces

