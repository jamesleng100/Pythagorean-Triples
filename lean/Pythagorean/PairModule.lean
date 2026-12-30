import Pythagorean.Intertwiner
import Pythagorean.CentralDifference
import Pythagorean.OperatorProblem

/-!
# Removing torsion from the sum of two cyclic subgroups

For two solutions, the difference of the two second operators takes
the whole sum into the first cyclic subgroup. On torsion it vanishes,
contradicting the escape estimate at the second ratio.
-/

noncomputable section

namespace Pythagorean.Labels

open Set Filter

variable {A ι : Type} [AddCommGroup A] {F : D → AddAut A}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t v : A} {f : A →+ A}

abbrev pairModule (F : D → AddAut A) (x z : A) := operatorCyclic F x ⊔ operatorCyclic F z

theorem Intertwines.pair (hf : Intertwines F f) (hv : v ∈ pairModule F x z) :
    f v ∈ pairModule F x z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := AddSubgroup.mem_sup.mp hv
  exact AddSubgroup.mem_sup.mpr ⟨_,hf.maps ha,_,hf.maps hb,(map_add f _ _).symm⟩

theorem Active.sample (hs : Active F u P x z t) : (operatorEvent F x z t).Nonempty := by
  by_contra hn
  exact hs ((Rare.empty u P).mono fun p hp => (hn ⟨p,hp⟩).elim)

theorem Active.third_mem (hs : Active F u P x z t) (hc : CommutingOperators F u P) :
    t ∈ pairModule F x z := by
  obtain ⟨p,hp⟩ := hs.sample
  change F (legOne p) x + F (legTwo p) z + t = 0 at hp
  have hh : F (legOne p) x + F (legTwo p) z ∈ pairModule F x z :=
    AddSubgroup.mem_sup.mpr ⟨_, ⟨_,hc.intertwines _,rfl⟩,_,⟨_,hc.intertwines _,rfl⟩,rfl⟩
  rw [eq_neg_of_add_eq_zero_left hp] at hh
  exact (pairModule F x z).neg_mem_iff.mp hh

theorem CommutingOperators.pair_difference (hc : CommutingOperators F u P)
    {p j : Param} (hp : p ∈ operatorEvent F x z t) (hj : j ∈ operatorEvent F x z t)
    (hv : v ∈ pairModule F x z) :
    F (legTwo p) v - F (legTwo j) v ∈ operatorCyclic F x := by
  change F (legOne p) x + F (legTwo p) z + t = 0 at hp
  change F (legOne j) x + F (legTwo j) z + t = 0 at hj
  obtain ⟨_,⟨f,hf,rfl⟩,_,⟨g,hg,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp hv
  have he : F (legTwo p) z - F (legTwo j) z = F (legOne j) x - F (legOne p) x := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm (F (legTwo p) z)]
    exact (eq_neg_of_add_eq_zero_left hp).trans (eq_neg_of_add_eq_zero_left hj).symm
  have h₁ : F (legTwo p) x - F (legTwo j) x ∈ operatorCyclic F x :=
    ⟨_,(hc.intertwines _).sub (hc.intertwines _),rfl⟩
  have h₂ : F (legOne j) x - F (legOne p) x ∈ operatorCyclic F x :=
    ⟨_,(hc.intertwines _).sub (hc.intertwines _),rfl⟩
  rw [map_add,map_add,add_sub_add_comm,← hf,← hf,← hg,← hg,← map_sub,← map_sub,he]
  exact (operatorCyclic F x).add_mem (hf.maps h₁) (hg.maps h₂)

variable [Countable A]

theorem Active.cyclic_free (hs : Active F u P x z t) (hc : CommutingOperators F u P)
    (hop : OperatorPrime u P) (hv : v ∈ operatorCyclic F x)
    {n : ℕ} (hn : 0 < n) (he : n • v = 0) : v = 0 := by
  obtain ⟨f,hf,rfl⟩ := hv
  have h := hs.map f hf
  rcases h.dichotomy hc.escape with hh | hh
  · exact hh.1
  · have hz : n • f z = 0 := (hs.faithful hc.escape
      (f := n • f) (fun q v => by
        change n • f (F q v) = F q (n • f v)
        rw [hf q,map_nsmul]) (Or.inl he)).2.1
    obtain ⟨p,k,hp,hk,h₁,h₂,h₃⟩ := h.prime_multiple hc.escape hh.2.1 hn hz
    exact ((h.scale k) (hop F hc p hp _ _ _ hk h₁ h₂ h₃)).elim

theorem Active.pair_free (hs : Active F u P x z t) (hc : CommutingOperators F u P)
    (hop : OperatorPrime u P) (hv : v ∈ pairModule F x z)
    {n : ℕ} (hn : 0 < n) (he : n • v = 0) : v = 0 := by
  obtain ⟨j,hj⟩ := hs.sample
  by_contra hn'
  apply hs
  apply (hc.second v hn' (F (legTwo j) v)).mono
  intro p hp
  exact sub_eq_zero.mp (hs.cyclic_free hc hop (hc.pair_difference hp hj hv) hn (by
    rw [smul_sub,← map_nsmul,← map_nsmul,he,map_zero,map_zero,sub_zero]))

end Pythagorean.Labels
