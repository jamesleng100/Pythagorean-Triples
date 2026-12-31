import Pythagorean.ScaleLaw

/-!
# Only finitely many moving labels modulo eventual equality have large mass
-/

noncomputable section

namespace Pythagorean.PrimeScale.Data

open Filter Finset Concentration
open scoped Topology

variable {ι G : Type} [CommGroup G] (d : Data ι G) {t ε : ℝ}

theorem atom_congr {v w : ι → G} (he : v =ᶠ[(d.P : Filter ι)] w) (t : ℝ) :
    d.atom t v = d.atom t w := by
  apply tendsto_nhds_unique _ (d.converges t w)
  refine (d.converges t v).congr' ?_
  filter_upwards [he] with i hi
  refine congrArg (mean (d.length t i)) ?_
  funext n
  simp only [indicator,hi]

theorem heavy_bound {n : ℕ} (v : Fin n → ι → G)
    (h : ∀ j, ε ≤ d.atom t (v j))
    (hs : ∀ j k, j ≠ k → ¬ v j =ᶠ[(d.P : Filter ι)] v k) : (n:ℝ)*ε ≤ 1 := by
  classical
  have he (j k : Fin n) : ∀ᶠ i in (d.P : Filter ι), v j i = v k i → j = k := by
    by_cases hj : j = k
    · exact Eventually.of_forall fun _ _ => hj
    have hh : ∀ᶠ i in (d.P : Filter ι), v j i ≠ v k i :=
      Ultrafilter.compl_mem_iff_notMem.mpr (hs j k hj)
    exact hh.mono fun i hi h' => (hi h').elim
  have ht := tendsto_finsetSum univ fun j _ => d.converges t (v j)
  have hu : ∑ j, d.atom t (v j) ≤ 1 := by
    apply le_of_tendsto ht
    filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (he j))] with i hi
    change ∑ j, mean (d.length t i) (d.indicator (v j) i) ≤ 1
    rw [← mean_sum]
    apply (mean_bounds (d.pos t i) ?_).2
    intro k
    refine ⟨sum_nonneg fun _ _ => (flag_bounds _).1,?_⟩
    by_cases hb : ∃ j, d.label i k = v j i
    · obtain ⟨j,hj⟩ := hb
      rw [sum_eq_single_of_mem j (mem_univ j)]
      · exact (flag_bounds _).2
      intro a _ ha
      have hn : d.label i k ≠ v a i := fun h' => ha (hi a j (h'.symm.trans hj))
      simp [indicator,flag,hn]
    push Not at hb
    simp [indicator,flag,hb]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun j _ => h j)).trans hu

theorem cover_masses (t : ℝ) (he : 0 < ε) :
    ∃ s : Finset (ι → G), ∀ v, ε ≤ d.atom t v → ∃ w ∈ s, v =ᶠ[(d.P : Filter ι)] w := by
  classical
  by_contra! hn
  let R := fun w v : ι → G => ¬ v =ᶠ[(d.P : Filter ι)] w
  obtain ⟨v,hv,hs⟩ := exists_seq_of_forall_finset_exists (fun v => ε ≤ d.atom t v) R
    (fun s _ => hn s)
  obtain ⟨n,h⟩ := exists_nat_gt (1/ε)
  apply ((div_lt_iff₀ he).mp h).not_ge
  refine d.heavy_bound (fun j : Fin n => v j.val) (fun j => hv j.val) ?_
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hh|hh
  · exact fun h' => hs j.val k.val hh h'.symm
  exact hs k.val j.val hh

end Pythagorean.PrimeScale.Data

