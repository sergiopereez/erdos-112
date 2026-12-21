import ComprobarSeis
import Mathlib.Data.Fin.Tuple.Sort

namespace Auditoria112
open Finset
set_option maxHeartbeats 2500000
private theorem cinco_eq {α : Type} (f : I → α) (j : I) :
    cinco (f 0) (f 1) (f 2) (f 3) (f 4) j = f j := by
  fin_cases j <;> rfl
private theorem codifica (H : Tabla) (h : ∀ j, (∑ i, (H i j).toNat) = 3) (j : I) :
    ∃ k : L, ∀ i, H i j = col k i := by
  have t := h j
  rw [Fin.sum_univ_five] at t
  obtain ⟨k,hk⟩ := columnas _ _ _ _ _ t
  refine ⟨k,fun i => ?_⟩
  exact (cinco_eq (fun r => H r j) i).symm.trans (hk i)

private theorem energia_eq (H : Tabla) :
    energia H = ∑ i, (((∑ j, (H i j).toNat) : ℤ)-3)^2 := by
  simp only [energia,coste,Fin.sum_univ_five,Nat.cast_add]

theorem seis (H : Tabla) (h : ∀ j, (∑ i, (H i j).toNat) = 3)
    (b : (∑ i, (((∑ j, (H i j).toNat) : ℤ)-3)^2) ≤ 2) :
    ∃ (k : Fin 6) (p q : Equiv.Perm I), ∀ i j, H (p i) (q j) = tipo k i j := by
  choose f hf using codifica H h
  let t := Tuple.sort f
  let g := f ∘ t
  have hm : Monotone g := Tuple.monotone_sort f
  let C := forma (g 0) (g 1) (g 2) (g 3) (g 4)
  have he (i j : I) : C i j = H i (t j) := by
    change col (cinco (g 0) (g 1) (g 2) (g 3) (g 4) j) i = H i (t j)
    rw [cinco_eq g]
    exact (hf (t j) i).symm
  have energy : energia C ≤ 2 := by
    rw [energia_eq]
    have cc (i : I) : (∑ j, ((C i j).toNat : ℤ)) = ∑ j, ((H i j).toNat : ℤ) := by
      simp only [he]
      exact Equiv.sum_comp t (fun j => ((H i j).toNat : ℤ))
    simp only [cc]
    exact b
  let n := aux (g 0) (g 1) (g 2) (g 3) (g 4)
  have ok : valida C n := todas (g 0) (g 1) (hm (by decide : (0:I) ≤ 1))
    (g 2) (hm (by decide : (1:I) ≤ 2)) (g 3) (hm (by decide : (2:I) ≤ 3))
    (g 4) (hm (by decide : (3:I) ≤ 4)) energy
  obtain ⟨hp,hq,s⟩ := ok
  have p : Function.Injective (dig n 0) := fun {i j} e => hp i j e
  have q : Function.Injective (dig n 5) := fun {i j} e => hq i j e
  let a := Equiv.ofBijective _ ⟨p,Finite.surjective_of_injective p⟩
  let d := Equiv.ofBijective _ ⟨q,Finite.surjective_of_injective q⟩
  refine ⟨indice n,a,d.trans t,fun i j => ?_⟩
  exact (he (dig n 0 i) (dig n 5 j)).symm.trans (s i j)

end Auditoria112
#print axioms Auditoria112.seis
#check Auditoria112.seis
