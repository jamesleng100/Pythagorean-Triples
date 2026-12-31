import Pythagorean.LocalCells

/-!
# A sequence approaching the local identity and taking distinct values
-/

noncomputable section

namespace Pythagorean.Local

open Set Filter
open scoped Topology

variable {G : Type}

def FiniteNear (f : D → G) : Prop :=
  ∃ B : Set G, B.Finite ∧ ∀ᶠ q in near, f q ∈ B

def step (n : ℕ) := cell n.factorial (1/(n+1:ℝ))

theorem shrinking {x : ℕ → D} {m : ℕ → ℕ} (hm : StrictMono m)
    (hx : ∀ n, x n ∈ step (m n)) : Tendsto x atTop near := by
  intro s hs
  obtain ⟨d,hd,δ,hδ,he⟩ := hs
  change ∀ᶠ n in atTop, x n ∈ s
  filter_upwards [hm.tendsto_atTop.eventually (eventually_ge_atTop d),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm.tendsto_atTop).eventually
      (gt_mem_nhds hδ)] with n hn ht
  exact he ⟨modulus_mono (Nat.dvd_factorial hd hn) (hx n).1,(hx n).2.trans ht⟩

theorem escape_sequence {f : D → G} (h : ¬ FiniteNear f) :
    ∃ x : ℕ → D, Tendsto x atTop near ∧ ∀ m n, m < n → f (x m) ≠ f (x n) := by
  classical
  let P := fun y : ℕ × D => y.2 ∈ step y.1
  let R := fun x y : ℕ × D => x.1 < y.1 ∧ f x.2 ≠ f y.2
  have hh (s : Finset (ℕ × D)) : ∃ y, P y ∧ ∀ x ∈ s, R x y := by
    let n := s.sup Prod.fst + 1
    let B := (f ∘ Prod.snd) '' (s : Set (ℕ × D))
    have he : ∃ q ∈ step n, f q ∉ B := by
      by_contra! he'
      exact h ⟨B,s.finite_toSet.image _,(show ∀ᶠ q in near, q ∈ step n from
        cell_mem (Nat.factorial_pos _) (by positivity)).mono he'⟩
    obtain ⟨q,hq,ht⟩ := he
    refine ⟨(n,q),hq,fun x hx => ⟨?_,fun he' => ht ⟨x,hx,he'⟩⟩⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hx)
  obtain ⟨x,hx,hy⟩ := exists_seq_of_forall_finset_exists P R (fun s _ => hh s)
  have hm : StrictMono (fun n => (x n).1) := fun i j hij => (hy i j hij).1
  exact ⟨fun n => (x n).2,shrinking hm hx,fun i j hij => (hy _ _ hij).2⟩

end Pythagorean.Local

