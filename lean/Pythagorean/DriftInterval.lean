import Pythagorean.DriftRegular
import Pythagorean.DriftImage
import Pythagorean.LocalMass

/-!
# From a uniform prefix bound to every admissible slice
-/

noncomputable section

namespace Pythagorean.Drift

open Finset Cube Signal
open scoped Classical

variable {Q N : ℕ} {s : Finset ℕ}

def residual (χ : Phase) (c : ZMod Q → ℂ) (n : ℕ) := phaseAt χ n - c n

def piece (s : Finset ℕ) (a : Fin Q) := s.filter fun n => n % Q = a.val

theorem piece_span (hs : Consecutive Q s) (hN : s ⊆ Icc 1 N)
    (a : Fin Q) (hne : (piece s a).Nonempty) :
    ∃ m l, m ≤ N ∧ l ≤ N ∧ piece s a = (Icc 1 m).filter
      (fun n => n%Q = a.val ∧ l < n) := by
  let u := (piece s a).min' hne
  let v := (piece s a).max' hne
  obtain ⟨hu,hu'⟩ := mem_filter.mp ((piece s a).min'_mem hne)
  obtain ⟨hv,hv'⟩ := mem_filter.mp ((piece s a).max'_mem hne)
  have h₁ : 1 ≤ u ∧ u ≤ N := mem_Icc.mp (hN hu)
  have h₂ : 1 ≤ v ∧ v ≤ N := mem_Icc.mp (hN hv)
  refine ⟨v,u-1,h₂.2,by omega,?_⟩
  ext n
  constructor
  · intro hn
    have h₃ : u ≤ n := min'_le _ _ hn
    have h₄ : n ≤ v := le_max' _ _ hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h₄⟩,(mem_filter.mp hn).2,by omega⟩
  intro hn
  obtain ⟨hn,hmod,hlo⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hs u hu v hv n (by omega) (mem_Icc.mp hn).2
    (hu'.trans hmod.symm),hmod⟩

theorem piece_sum (hs : Consecutive Q s) (hN : s ⊆ Icc 1 N) (a : Fin Q)
    (χ : Phase) (c : ZMod Q → ℂ) :
    ∃ m l, m ≤ N ∧ l ≤ N ∧
      ∑ n ∈ piece s a, residual χ c n =
        partialSum (centeredClass χ (c a.val) Q a) m -
        partialSum (centeredClass χ (c a.val) Q a) l := by
  by_cases hn : (piece s a).Nonempty
  · obtain ⟨m,l,hm,hl,he⟩ := piece_span hs hN a hn
    have hlm : l ≤ m := by
      obtain ⟨n,h⟩ := hn
      rw [he] at h
      exact (mem_filter.mp h).2.2.le.trans (mem_Icc.mp (mem_filter.mp h).1).2
    refine ⟨m,l,hm,hl,?_⟩
    have hsmall : Icc 1 l = (Icc 1 m).filter (fun n => n ≤ l) := by
      ext n
      simp only [mem_filter,mem_Icc]
      omega
    rw [he,partialSum,partialSum,hsmall,sum_filter,sum_filter,← sum_sub_distrib]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n % Q = a.val
    · have hx : (n:ZMod Q) = a.val := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr
        (h.trans (Nat.mod_eq_of_lt a.isLt).symm)
      by_cases h' : n ≤ l
      · simp [h,h',h'.not_gt]
      simp [h,h',not_le.mp h',residual,centeredClass,byResidue,phaseAt,hx]
    simp [h,centeredClass,byResidue]
  exact ⟨0,0,Nat.zero_le _,Nat.zero_le _,by rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,sub_self]⟩

theorem interval_bound (hQ : 0 < Q) (hs : Consecutive Q s) (hN : s ⊆ Icc 1 N)
    (χ : Phase) (c : ZMod Q → ℂ) {α : ℝ}
    (hb : ∀ a : Fin Q, ∀ m ≤ N, ‖partialSum (centeredClass χ (c a.val) Q a) m‖ ≤ α) :
    ‖∑ n ∈ s, residual χ c n‖ ≤ Q * (2*α) := by
  let π := fun n => (⟨n%Q,Nat.mod_lt n hQ⟩ : Fin Q)
  have he : (∑ a : Fin Q, ∑ n ∈ piece s a, residual χ c n) =
      ∑ n ∈ s, residual χ c n := by
    rw [← Residues.sum_classes s π]
    refine sum_congr rfl fun a _ => ?_
    have hx : piece s a = s.filter fun n => π n = a := by
      ext n
      simp [piece,π,Fin.ext_iff]
    rw [hx]
  rw [← he]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 2*α) ?_).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]))
  intro a _
  obtain ⟨m,l,hm,hl,heq⟩ := piece_sum hs hN a χ c
  rw [heq,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb a _ hm) (hb a _ hl))

end Pythagorean.Drift

