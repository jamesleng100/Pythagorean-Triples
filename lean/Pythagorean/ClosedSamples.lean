import Pythagorean.AlgebraicTransfer

/-!
# The ambient field of a generic sample is algebraically closed
-/

noncomputable section

namespace Pythagorean.Faces

open Polynomial Filter Finset

variable {X K : Type} [Field K]

theorem witness_coeff {n j : ℕ} (c : ℕ → K) (hj : j < n) : (witness n c).coeff j = c j := by
  unfold witness
  rw [finsetSum_coeff,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  intro i _ hi
  simp [coeff_C_mul,coeff_X_pow,hi.symm]

theorem sample_algebraically_closed [IsAlgClosed K] (P : Ultrafilter X) :
    IsAlgClosed (Values P K) := by
  classical
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have hs (j : ℕ) : ∃ f : X → K, sampleMap P f = p.coeff j := by
    generalize p.coeff j = y
    refine Germ.inductionOn y (fun f => ?_)
    exact ⟨f,rfl⟩
  choose c hc using hs
  let d := p.natDegree
  have hn : ∀ᶠ x in (P : Filter X), c d x ≠ 0 := by
    apply Ultrafilter.compl_mem_iff_notMem.mpr
    intro he
    exact (leadingCoeff_ne_zero.mpr hp.ne_zero) ((hc d).symm.trans (zero_at_sample.mpr he))
  let q := fun x => witness (d+1) (fun j => c j x)
  have hh : ∀ᶠ x in (P : Filter X), ∃ t : K, (q x).IsRoot t := by
    filter_upwards [hn] with x hx
    have he : (q x).coeff d ≠ 0 := by
      rw [show (q x).coeff d = c d x from witness_coeff _ (Nat.lt_succ_self d)]
      exact hx
    exact IsAlgClosed.exists_root _ (degree_ne_of_natDegree_ne
      (hp.natDegree_pos.trans_le (le_natDegree_of_ne_zero he)).ne')
  have hr (x : X) : ∃ t : K, (∃ y : K, (q x).IsRoot y) → (q x).IsRoot t := by
    by_cases h : ∃ y : K, (q x).IsRoot y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose t ht using hr
  let f := ∑ j ∈ range (d+1), c j * t^j
  have hf : sampleMap P f = 0 := by
    apply zero_at_sample.mpr
    filter_upwards [hh] with x hx
    have he : (q x).eval (t x) = 0 := ht x hx
    rw [eval,show q x = witness (d+1) (fun j => c j x) from rfl,eval_witness] at he
    simpa only [f,Finset.sum_apply,Pi.mul_apply,Pi.pow_apply,RingHom.id_apply] using he
  refine ⟨sampleMap P t,?_⟩
  rw [eval,eval₂_eq_sum_range]
  simpa only [f,map_sum,map_mul,map_pow,hc,RingHom.id_apply,d] using hf

end Pythagorean.Faces

