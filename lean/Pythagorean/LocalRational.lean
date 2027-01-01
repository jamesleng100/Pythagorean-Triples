import Pythagorean.LocalAssemble
import Pythagorean.LocalTable

/-!
# The characteristic-zero Fourier profile under cyclic structure

The small-prime cutoff and valuation depth are fixed before we see the
sparse set or the sequence of groups. The cutoff and depth in the second
periodic table are allowed to depend on the sparse set.
-/

noncomputable section

namespace Pythagorean

open Gaussian Principal Finset Filter Sieve Concentration
open scoped Classical

namespace Residues

variable {L : Eight → Lattice} {δ η ρ : ℝ}

theorem rational_experiments (hs : Cube.Structure) (hL : Separate L)
    (hd : 0 < δ) (he : 0 < η) (hr : 0 < ρ) :
    ∃ Q C : ℕ, 0 < C ∧ ∀ (P : Ultrafilter ℕ) (N : ℕ → ℕ), (∀ i, 0 < N i) →
      Tendsto N P atTop → ∀ (G : ℕ → Type) [∀ i, CommGroup (G i)] (U : ∀ i, D →* G i)
      (B : Set ℕ), Sparse B →
      (∀ p : ℕ, p.Prime → p ∉ B → ∀ᶠ i in (P : Filter ℕ), U i (posNat p) = 1) →
      ∀ᶠ i in (P : Filter ℕ), ∃ X : Experiment L (N i) C δ ρ (U i),
        FewRatios (fun n => U i (posNat n.val)) X.residual Q (η/2) := by
  let τ := accuracy δ η ρ
  have ht : 0 < τ := accuracy_pos hd he hr
  have ht' := accuracy_le (show τ ≤ accuracy δ η ρ from le_rfl)
  obtain ⟨Y,hY⟩ := loss_tail (half_pos hr)
  let a := max Y (cap L)
  have ha : ∀ p ∈ primes a, Nat.Prime p := fun _ hp => (mem_primes.mp hp).1
  obtain ⟨H,_,hH⟩ := deep_cutoff ha (by positivity : 0 < τ/3)
  let Q := period (primes a) H
  letI : NeZero Q := ⟨(period_pos ha H).ne'⟩
  refine ⟨Q,count Q,Fintype.card_pos,?_⟩
  intro P N hn hg G _ U B hB hu
  obtain ⟨b,hb⟩ := exception_tail hB (by positivity : 0 < τ/3)
  let s := tailPrimes B a b
  have hsp (p) (hp : p ∈ s) : p.Prime ∧ a < p := ⟨(tail_spec hp).1,(tail_spec hp).2.2⟩
  have hpr : ∀ p ∈ s, Nat.Prime p := fun p hp => (hsp p hp).1
  have hdis : Disjoint (primes a) s :=
    Finset.disjoint_left.mpr fun p hm hp => (hsp p hp).2.not_ge (mem_primes.mp hm).2
  obtain ⟨K,hk,hK⟩ := deep_cutoff hpr (by positivity : 0 < τ/3)
  let R := period s K
  letI : NeZero R := ⟨(period_pos hpr K).ne'⟩
  have hc : Q.Coprime R := period_pair ha hpr hdis H K
  obtain ⟨V,hv,hf⟩ := split_moving U a B hu
  let S := fun i => table (U i) (primes a) H
  let W := fun i => table (U i) s K
  have hw (i) : Independent L (W i) (ρ/2) := by
    have hh (p) (hp : p ∈ s) : p.Prime ∧ cap L < p :=
      ⟨hpr p hp,(le_max_right _ _).trans_lt (hsp p hp).2⟩
    exact (table_independent hL (U i) hk hh R rfl).mono
      (hY s (fun p hp => (le_max_left _ _).trans_lt (hsp p hp).2)).le
  have hfit (i) : Fit (N i) (U i) (S i) (model (V i) (W i)) τ :=
    fit_tables (hf i) hH.le hK.le (hb b le_rfl) _
  filter_upwards [experiments hs hL hc hd hr ht.le ht'.2 hn hg hv S W hw hfit] with i hi
  obtain ⟨X,hx,_⟩ := hi
  refine ⟨X,?_⟩
  rw [hx]
  obtain ⟨T,hT,hE⟩ := (hfit i).few (hn i)
  exact ⟨T,hT,hE.trans ht'.1⟩

end Residues

theorem Cube.Structure.rational_profile (hs : Cube.Structure) : FourierProfile 1 := by
  intro L hL δ η ρ hd he hr
  obtain ⟨Q,C,hC,hQ⟩ := Residues.rational_experiments hs hL hd he hr
  refine ⟨Q,0,?_⟩
  intro P N hn hg G _ U F _ _ hF f u _ hB
  have ho (x : F) : x = 1 := by
    obtain ⟨a,ha⟩ := hF x
    simpa using ha
  refine ⟨C,hC,?_⟩
  have hu (p : ℕ) (_ : p.Prime)
      (hp : p ∉ {q | ¬ ∀ᶠ i in (P : Filter ℕ), U i (posNat q) = f i (u q)}) :
      ∀ᶠ i in (P : Filter ℕ), U i (posNat p) = 1 := by
    have hh : ∀ᶠ i in (P : Filter ℕ), U i (posNat p) = f i (u p) :=
      Classical.byContradiction hp
    simpa only [ho (u p),map_one] using hh
  filter_upwards [hQ P N hn hg G U _ hB hu] with i hi
  obtain ⟨X,hx⟩ := hi
  exact ⟨X,Or.inl hx⟩

end Pythagorean

