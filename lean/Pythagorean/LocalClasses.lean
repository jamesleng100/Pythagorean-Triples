import Pythagorean.LocalCover
import Pythagorean.FinitePrimeValues

/-!
# Every fixed grid has finitely many first-ratio classes

Prime factors above the cutoff give classes of units. The prime
product below the cutoff is fixed by the grid draw.
-/

noncomputable section

namespace Pythagorean.Local

open Set

variable {d : ℕ}

def coprimeClasses (d : ℕ) :=
  {x | ∃ a : ℕ, 0 < a ∧ a.Coprime d ∧ coset d (posNat a) = x}

theorem finite_coprime (hd : 0 < d) : (coprimeClasses d).Finite := by
  let P := fun a b : ℕ => 0 < a ∧ a.Coprime d ∧ a % d = b
  have hh (b : ℕ) : {x | ∃ a : ℕ, P a b ∧ coset d (posNat a) = x}.Subsingleton := by
    rintro _ ⟨a,⟨ha,_,hb⟩,rfl⟩ _ ⟨c,⟨hc,hc',hd'⟩,rfl⟩
    exact coset_eq.mpr ⟨a,c,ha,hc,hc',hb.trans hd'.symm,rfl⟩
  have hf := (finite_Iio d).biUnion (fun b _ => (hh b).finite)
  apply hf.subset
  rintro _ ⟨a,ha,hc,rfl⟩
  exact mem_iUnion₂.mpr ⟨a%d,Nat.mod_lt _ hd,a,⟨ha,hc,rfl⟩,rfl⟩

def unitClasses (d : ℕ) : Subgroup (Classes d) where
  carrier := Set.image2 (· / ·) (coprimeClasses d) (coprimeClasses d)
  one_mem' := by
    have h : coset d (posNat 1) ∈ coprimeClasses d := ⟨1,Nat.zero_lt_one,Nat.coprime_one_left _,rfl⟩
    exact ⟨_,h,_,h,div_self' _⟩
  inv_mem' := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(inv_div _ _).symm⟩
  mul_mem' := by
    have h {x y} (hx : x ∈ coprimeClasses d) (hy : y ∈ coprimeClasses d) :
        x*y ∈ coprimeClasses d := by
      obtain ⟨a,ha,hc,rfl⟩ := hx
      obtain ⟨b,hb,he,rfl⟩ := hy
      exact ⟨a*b,mul_pos ha hb,hc.mul_left he,by rw [posNat_mul ha hb,map_mul]⟩
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨a,ha,b,hb,rfl⟩
    exact ⟨_,h hx ha,_,h hy hb,(div_mul_div_comm x y a b).symm⟩

theorem units_finite (hd : 0 < d) : ((unitClasses d : Set (Classes d))).Finite :=
  (finite_coprime hd).image2 (· / ·) (finite_coprime hd)

theorem prime_class (hd : 0 < d) {p : ℕ} (hp : p.Prime) (h : d < p) :
    coset d (posNat p) ∈ unitClasses d := by
  have ht := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd h)
  have he : posNat 1 = 1 := by apply Subtype.ext; simp
  exact ⟨_,⟨p,hp.pos,ht,rfl⟩,_,⟨1,Nat.zero_lt_one,Nat.coprime_one_left _,rfl⟩,
    by simp only [he,map_one,div_one]⟩

theorem grid_classes (hd : 0 < d) (s : Sieve.Scales) (h : d ≤ s.Y)
    (z : s.Draw) {A B : ℕ} (ho : B ≤ A) :
    ∃ C : Set (Classes d), C.Finite ∧ ∀ {N} (x : Grid.Square N),
      coset d (legOne ((s.grid z A B ho).shape x)) ∈ C := by
  let y := s.lowProduct z (coset d)
  refine ⟨_,(units_finite hd).image (fun c => c*y),?_⟩
  intro N x
  have hn : ¬ Concentration.exceptional (Sieve.outside (coset d) (unitClasses d)) s.Y
      ((s.grid z A B ho).shape x) := by
    rintro ⟨p,hp,hh,hy,_⟩
    exact hh (prime_class hd hp (h.trans_lt hy))
  have ht := (s.block_remainders (coset d) (unitClasses d) z ho x hn).1
  exact ⟨_,ht,div_mul_cancel _ _⟩

end Pythagorean.Local

