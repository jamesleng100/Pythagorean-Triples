import Pythagorean.LayerSets
import Pythagorean.FrobeniusCost

/-!
# Uniform delay on almost every layer

A bound for every choice of one bad entry per layer yields one common
bound valid simultaneously for all entries on almost every layer.
-/

noncomputable section

namespace Pythagorean.Faces.Layer

open Filter Set

variable {P : Ultrafilter ℕ}

theorem uniform_on_ultra (hp : (P : Filter ℕ) ≤ atTop) {J : ℕ → Type} [∀ n, Nonempty (J n)]
    (R : ∀ n, J n → ℕ → Prop)
    (hm : ∀ n x, ∀ i j : ℕ, i ≤ j → R n x i → R n x j)
    (h : ∀ f : ∀ n, J n, ∃ j, ∀ᶠ n in (P : Filter ℕ), R n (f n) j) :
    ∃ j, ∀ᶠ n in (P : Filter ℕ), ∀ x, R n x j := by
  classical
  by_contra hn
  have hb (j : ℕ) : ∀ᶠ n in (P : Filter ℕ), ∃ x, ¬ R n x j := by
    have h' : ∀ᶠ n in (P : Filter ℕ), ¬ ∀ x, R n x j :=
      Ultrafilter.compl_mem_iff_notMem.mpr fun he => hn ⟨j,he⟩
    exact h'.mono fun _ hh => not_forall.mp hh
  let B := fun n => (Finset.range (n+1)).filter (fun j => ∃ x, ¬ R n x j)
  have he (n : ℕ) : ∃ x : J n, ∀ j ∈ B n, ¬ R n x j := by
    by_cases hne : (B n).Nonempty
    · obtain ⟨x,hx⟩ := (Finset.mem_filter.mp (Finset.max'_mem (B n) hne)).2
      exact ⟨x,fun j hj => mt (hm n x j _ (Finset.le_max' _ _ hj)) hx⟩
    exact ⟨Classical.arbitrary _,fun _ hj => (hne ⟨_,hj⟩).elim⟩
  choose f hf using he
  obtain ⟨j,hj⟩ := h f
  obtain ⟨n,h₁,h₂,h₃⟩ := (hj.and ((hb j).and ((eventually_ge_atTop j).filter_mono hp))).exists
  exact hf n j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h₃),h₂⟩) h₁

variable {X K I : Type} [Field K] {Q : ℕ → Ultrafilter X} {F : Fields Q K}

theorem uniform_delay (p : ℕ) [Fact p.Prime] [∀ m, CharP (Values (Q m) K) p]
    (hp : (P : Filter ℕ) ≤ atTop) [Nonempty I]
    (S T : ∀ m, I → Set (Values (Q m) K))
    (h : ∀ i : ℕ → I, gather P (fun m => T m (i m)) ⊆
      acl (field P F) (gather P (fun m => S m (i m)))) :
    ∃ j, ∀ᶠ m in (P : Filter ℕ), ∀ i, Delay p j (hull (F m) (S m i)) (T m i) := by
  let J := fun m => I × Values (Q m) K
  let R := fun m (z : J m) (j : ℕ) => z.2 ∈ T m z.1 → Bounded (hull (F m) (S m z.1)) z.2 j
  have hh (f : ∀ m, J m) : ∃ j, ∀ᶠ m in (P : Filter ℕ), R m (f m) j := by
    by_cases ht : ∀ᶠ m in (P : Filter ℕ), (f m).2 ∈ T m (f m).1
    · let x := pack P (fun m => (f m).2)
      have hx : x ∈ gather P (fun m => T m (f m).1) :=
        mem_gather.mpr (((cut_pack P _).and ht).mono fun _ hh => hh.1.symm ▸ hh.2)
      obtain ⟨j,hj⟩ := transfer (T := fun m => S m (f m).1)
        (fun _ hy => mem_gather.mp hy) (h (fun m => (f m).1) hx)
      refine ⟨j,?_⟩
      filter_upwards [hj,cut_pack P (fun m => (f m).2)] with m hm he
      unfold x at hm
      rw [he] at hm
      exact fun _ => hm
    have he : ∀ᶠ m in (P : Filter ℕ), (f m).2 ∉ T m (f m).1 :=
      Ultrafilter.compl_mem_iff_notMem.mpr ht
    exact ⟨0,he.mono fun _ hm hx => (hm hx).elim⟩
  obtain ⟨j,hj⟩ := uniform_on_ultra hp (J := J) R
    (fun _ _ _ _ hij h hz => (h hz).mono hij) hh
  exact ⟨j,hj.mono fun m hm i => Delay.of_bounded fun x hx => hm (i,x) hx⟩

end Pythagorean.Faces.Layer

