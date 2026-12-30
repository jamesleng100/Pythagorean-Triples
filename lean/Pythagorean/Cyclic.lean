import Pythagorean.PrimeReduction

/-!
# The whole cyclic group is torsion-free after excluding prime tuples

A new middle label is admissible if, for every solution at fixed lifts,
it gives another solution with those same lifts and with the other two
labels taken from fixed finite sets. These labels form a subgroup.
-/

noncomputable section

namespace Pythagorean.Labels

open Filter Set

variable {A H Λ ι : Type} [AddCommGroup A] [Group H] [CommGroup Λ]
  {σ : H →* Λ} {γ : D → Λ} {R : H →* AddAut A} {L : Finset H}
  {u : ι → Weights} {P : Ultrafilter ι} {x z t : A}

def cyclic (R : H →* AddAut A) (z : A) : AddSubgroup A :=
  AddSubgroup.closure (range fun d => R d z)

theorem cyclic_self (R : H →* AddAut A) (z : A) : z ∈ cyclic R z :=
  AddSubgroup.subset_closure ⟨1,by change R 1 z = z; rw [map_one]; rfl⟩

def transferable (R : H →* AddAut A) (x z t : A) : AddSubgroup A := by
  classical
  exact {
    carrier := {v | ∃ X W : Finset A, ∀ g j, R g x + R j z + t = 0 →
      ∃ a ∈ X, ∃ b ∈ W, R g a + R j v + b = 0}
    zero_mem' := ⟨{0},{0},fun _ _ _ => ⟨0,by simp,0,by simp,by simp⟩⟩
    add_mem' := by
      rintro v w ⟨X,W,hv⟩ ⟨X',W',hw⟩
      refine ⟨(X ×ˢ X').image (fun p => p.1+p.2),(W ×ˢ W').image (fun p => p.1+p.2),?_⟩
      intro g j h
      obtain ⟨a,ha,b,hb,he⟩ := hv g j h
      obtain ⟨c,hc,d,hd,hf⟩ := hw g j h
      refine ⟨a+c,Finset.mem_image.mpr ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,rfl⟩,
        b+d,Finset.mem_image.mpr ⟨(b,d),Finset.mem_product.mpr ⟨hb,hd⟩,rfl⟩,?_⟩
      rw [map_add,map_add,add_add_add_comm (R g a),add_add_add_comm _ _ b,he,hf,add_zero]
    neg_mem' := by
      rintro v ⟨X,W,hv⟩
      refine ⟨X.image Neg.neg,W.image Neg.neg,?_⟩
      intro g j h
      obtain ⟨a,ha,b,hb,he⟩ := hv g j h
      refine ⟨-a,Finset.mem_image_of_mem _ ha,-b,Finset.mem_image_of_mem _ hb,?_⟩
      rw [map_neg,map_neg,← neg_add,← neg_add,he,neg_zero]
  }

theorem SmallKernel.same_coset (hk : SmallKernel σ R) (d : H) (x : A) :
    ∃ X : Finset A, ∀ g, σ g = σ d → R g x ∈ X := by
  obtain ⟨B,hB⟩ := hk (R d x)
  refine ⟨B,?_⟩
  intro g hg
  have hb := hB (g*d⁻¹) (by rw [map_mul,map_inv,hg,mul_inv_cancel])
  change (R (g*d⁻¹) * R d) x ∈ B at hb
  rwa [← map_mul,inv_mul_cancel_right] at hb

theorem SmallKernel.cyclic_transfer (hk : SmallKernel σ R) (x z t : A) :
    cyclic R z ≤ transferable R x z t := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨d,rfl⟩
  obtain ⟨X,hX⟩ := hk.same_coset d x
  obtain ⟨W,hW⟩ := hk.same_coset d t
  refine ⟨X,W,?_⟩
  intro g j h
  let k := j*d*j⁻¹
  have h₀ : σ k = σ d := by simp [k,mul_comm (σ j) (σ d)]
  refine ⟨R (g⁻¹*k*g) x,hX _ (by simp [h₀,mul_comm (σ g)⁻¹ (σ d)]),R k t,hW _ h₀,?_⟩
  change (R g * R (g⁻¹*k*g)) x + (R j * R d) z + R k t = 0
  have hk' : j*d = k*j := by simp [k]
  rw [← map_mul,← map_mul,← mul_assoc g, mul_inv_cancel_left,hk',map_mul R k g,map_mul R k j]
  change R k (R g x) + R k (R j z) + R k t = 0
  rw [← map_add,← map_add,h,map_zero]

theorem Surviving.cyclic (hs : Surviving σ γ R u P L x z t) (hk : SmallKernel σ R)
    {v : A} (hv : v ∈ Labels.cyclic R z) :
    ∃ a b, Surviving σ γ R u P L a v b := by
  obtain ⟨X,W,hv'⟩ := hk.cyclic_transfer x z t hv
  by_contra! hn
  apply hs
  have hu : Rare u P (⋃ a ∈ X, ⋃ b ∈ W, relation σ γ R L a v b) := by
    refine Rare.finiteUnion fun a _ => Rare.finiteUnion fun b _ => ?_
    by_contra he
    exact hn a b he
  apply hu.mono
  rintro p ⟨g,j,hg,hj,h⟩
  obtain ⟨a,ha,b,hb,he⟩ := hv' g j h
  exact mem_iUnion₂.mpr ⟨a,ha,mem_iUnion₂.mpr ⟨b,hb,g,j,hg,hj,he⟩⟩

theorem Surviving.cyclic_torsion_free (hs : Surviving σ γ R u P L x z t)
    (hk : SmallKernel σ R) (he : Escape σ γ R u P) (hp : ExcludePrime σ γ R u P)
    {v : A} (hv : v ∈ Labels.cyclic R z) (n : ℕ) (hn : 0 < n) (h : n • v = 0) :
    v = 0 := by
  by_contra hv₀
  obtain ⟨a,b,hs'⟩ := hs.cyclic hk hv
  exact (hs'.no_torsion he hp hv₀ n hn).2.1 h

end Pythagorean.Labels
