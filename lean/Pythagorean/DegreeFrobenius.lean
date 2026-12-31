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

theorem separable_pow {y : E} (h : IsSeparable L y) (r : ℕ) : IsSeparable L (y^r) :=
  mem_separableClosure_iff.mp
    ((separableClosure L E).pow_mem (mem_separableClosure_iff.mpr h) r)

theorem expand_separable {g : Polynomial L} (hg : g.Separable) {k : ℕ}
    (he : expand L k g = minpoly L x) : IsSeparable L (x^k) := by
  apply hg.of_dvd
  apply minpoly.dvd
  rw [← expand_aeval,he,minpoly.aeval]

theorem prime_growth {p : ℕ} (hp : p.Prime) (d : ℕ) : d < p^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    exact lt_of_le_of_lt ih (lt_mul_of_one_lt_right (pow_pos hp.pos d) hp.one_lt)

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
  have hm : m ≤ n :=
    (prime_growth hp m).le.trans
      ((Nat.le_mul_of_pos_left _ hb).trans (ha.le.trans h.minimal))
  rw [← Nat.add_sub_of_le hm,pow_add,pow_mul]
  exact separable_pow (expand_separable hg he) _

theorem Bounded.enlarge (h : Bounded L x n) (he : L ≤ B) : Bounded B x n := by
  obtain ⟨f,hf,hh,ha⟩ := h
  let i := Subfield.inclusion he
  refine ⟨f.map i,map_ne_zero hf,(natDegree_map_le.trans hh),?_⟩
  rw [aeval_def,eval₂_map]
  rw [aeval_def] at ha
  exact ha

end Pythagorean.Faces

