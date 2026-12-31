import Pythagorean.SignalFinite
import Pythagorean.CubeStructure

/-!
# A common mean at all fixed dilates of the interval
-/

noncomputable section

namespace Pythagorean.Signal

open Sieve Pythagorean.Cube Filter Concentration
open scoped Topology

variable {ι : Type} {d : PrimeScale.Data ι Circle}

def TendsOne (d : PrimeScale.Data ι Circle) :=
  ∀ n : ℕ, 0 < n → Tendsto (fun i => phaseAt (d.η i) n) d.P (𝓝 1)

theorem sparse_empty : Sparse ∅ := by
  intro ε he
  refine ⟨0,fun s hs => ?_⟩
  have ht : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hm => (hs p hm).2.1
  simpa [ht] using he

theorem TendsOne.coherent (h : TendsOne d) : Coherent d 1 := by
  refine ⟨∅,sparse_empty,fun p hp _ => ?_⟩
  simpa only [MonoidHom.one_apply,Circle.coe_one,phaseAt] using h p hp.pos

def dilate (d : PrimeScale.Data ι Circle) (t : ℝ) : PrimeScale.Data ι Circle :=
  ⟨d.P,d.length t,d.pos t,d.large t,d.η⟩

theorem TendsOne.dilate (h : TendsOne d) (t : ℝ) : TendsOne (Signal.dilate d t) := h

def CommonMean (d : PrimeScale.Data ι Circle) (c : ℂ) :=
  ∀ t : ℝ, Tendsto (fun i => average (d.length t i) (phaseAt (d.η i))) d.P (𝓝 c)

theorem TendsOne.common_mean (h : TendsOne d) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ CommonMean d c := by
  let D' : Signal.Data ι :=
    { toData := d
      v := fun i => phaseAt (d.η i)
      small := fun _ _ => (Circle.norm_coe _).le
      bad := ∅
      sparse := sparse_empty
      χ := 1
      mult := fun p hp _ i n hn => by
        rw [phaseAt,phaseAt,posNat_mul hp.pos hn,map_mul,Circle.coe_mul]
      phase := fun p hp _ => by
        simpa only [MonoidHom.one_apply,Circle.coe_one,phaseAt] using h p hp.pos }
  refine ⟨D'.value 0,D'.bound 0,fun t => ?_⟩
  have he : D'.value t = D'.value 0 :=
    D'.constant_of_power (m := 1) zero_lt_one (fun _ _ _ => by simp [D']) t
  have hl := D'.converges t
  rw [he] at hl
  exact hl

end Pythagorean.Signal

