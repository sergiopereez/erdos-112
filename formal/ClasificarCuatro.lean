import Clasificar
import ComprobarCuatro

namespace Auditoria112
open Finset
set_option maxHeartbeats 2800000
private theorem cinco_eq {α : Type} (f : I → α) (j : I) :
    cinco (f 0) (f 1) (f 2) (f 3) (f 4) j = f j := by
  fin_cases j <;> rfl
def peso (H : Tabla) (j : I) : ℕ := ∑ i, (H i j).toNat
private theorem codifica4 (H : Tabla) (h : ∀ j, 2 ≤ peso H j ∧ peso H j ≤ 4) (j : I) :
    ∃ k : J, capa k = peso H j ∧ ∀ i, H i j = col4 k i := by
  obtain ⟨hl,hu⟩ := h j
  unfold peso at hl hu ⊢
  rw [Fin.sum_univ_five] at hl hu ⊢
  obtain ⟨k,t,hk⟩ := columnas4 _ _ _ _ _ hl hu
  refine ⟨k,t,fun i => ?_⟩
  exact (cinco_eq (fun r => H r j) i).symm.trans (hk i)

def variacion (f : I → ℕ) : ℤ := ∑ i, ((f i:ℤ)-3)^2

private theorem cincoOrdenados :
    ∀ a b c d e : Fin 5, 2 ≤ a.val → a ≤ b → b ≤ c → c ≤ d → d ≤ e →
    a.val+b.val+c.val+d.val+e.val = 15 →
    ((a.val:ℤ)-3)^2 + ((b.val:ℤ)-3)^2 + ((c.val:ℤ)-3)^2 +
      ((d.val:ℤ)-3)^2 + ((e.val:ℤ)-3)^2 = 2 →
    a.val=2 ∧ b.val=3 ∧ c.val=3 ∧ d.val=3 ∧ e.val=4 := by decide +kernel

private theorem grados (f : I → ℕ) (u : ∀ j, 2 ≤ f j ∧ f j ≤ 4)
    (s : (∑ j, f j) = 15) (e : variacion f = 2) (t : Monotone f) :
    f 0 = 2 ∧ f 1 = 3 ∧ f 2 = 3 ∧ f 3 = 3 ∧ f 4 = 4 := by
  let g (j : I) : Fin 5 := ⟨f j, Nat.lt_succ_of_le (u j).2⟩
  unfold variacion at e
  rw [Fin.sum_univ_five] at s e
  exact cincoOrdenados (g 0) (g 1) (g 2) (g 3) (g 4) (u 0).1
    (t (by decide : (0:I) ≤ 1)) (t (by decide : (1:I) ≤ 2))
    (t (by decide : (2:I) ≤ 3)) (t (by decide : (3:I) ≤ 4)) s e

theorem cuatro (H : Tabla) (h : ∀ j, 2 ≤ peso H j ∧ peso H j ≤ 4)
    (s : (∑ j, peso H j) = 15) (e : variacion (peso H) = 2)
    (r : variacion (fun i => ∑ j, (H i j).toNat) = 2)
    (row : ∀ i j, i ≠ j → (∑ k, (H i k && H j k).toNat) ≤ 2)
    (col : ∀ i j, i ≠ j → (∑ k, (H k i && H k j).toNat) ≤ 2) :
    ∃ (k : Fin 4) (p q : Equiv.Perm I), ∀ i j, H (p i) (q j) = tipo4 k i j := by
  choose f hf heq using codifica4 H h
  let t := Tuple.sort f
  let g := f ∘ t
  have hm : Monotone g := Tuple.monotone_sort f
  have ha (j : I) : capa (g j) = peso H (t j) := hf (t j)
  have so : Monotone (fun j => peso H (t j)) := by
    intro i j ij
    simp only [←ha]
    have hle : (g i).val ≤ (g j).val := hm ij
    unfold capa
    split_ifs <;> omega
  have hs : (∑ j, peso H (t j)) = 15 := (Equiv.sum_comp t _).trans s
  have eh : variacion (fun j => peso H (t j)) = 2 :=
    (Equiv.sum_comp t (fun j => ((peso H j:ℤ)-3)^2)).trans e
  have hg := grados _ (fun j => h (t j)) hs eh so
  simp only [←ha] at hg
  have sizes : (g 0).val < 10 ∧ 10 ≤ (g 1).val ∧ (g 1).val < 20 ∧
      (g 2).val < 20 ∧ (g 3).val < 20 ∧ 20 ≤ (g 4).val := by
    have low (x : J) : capa x = 2 → x.val < 10 := by unfold capa; split_ifs <;> omega
    have mid (x : J) : capa x = 3 → 10 ≤ x.val ∧ x.val < 20 := by unfold capa; split_ifs <;> omega
    have hi (x : J) : capa x = 4 → 20 ≤ x.val := by unfold capa; split_ifs <;> omega
    obtain ⟨a,b,c,d,z⟩ := hg
    exact ⟨low _ a,(mid _ b).1,(mid _ b).2,(mid _ c).2,(mid _ d).2,hi _ z⟩
  let C := forma4 (g 0) (g 1) (g 2) (g 3) (g 4)
  have he (i j : I) : C i j = H i (t j) := by
    change col4 (cinco (g 0) (g 1) (g 2) (g 3) (g 4) j) i = H i (t j)
    rw [cinco_eq g]
    exact (heq (t j) i).symm
  have energy : energia C = 2 := by
    have cs (i : I) : (∑ j, (C i j).toNat) = ∑ j, (H i j).toNat := by
      simp only [he]
      exact Equiv.sum_comp t (fun j => (H i j).toNat)
    have ve : variacion (fun i => ∑ j, (C i j).toNat) = 2 := by
      simp only [cs]; exact r
    simp only [variacion,Fin.sum_univ_five] at ve
    exact ve
  have jo (M : Tabla) (i j : I) : junta M i j = ∑ k, (M i k && M j k).toNat :=
    (Fin.sum_univ_five (fun k => (M i k && M j k).toNat)).symm
  have co : cruces C := by
    intro i j ij
    simp only [jo,he]
    exact (Equiv.sum_comp t (fun k => (H i k && H j k).toNat)).trans_le (row i j ij.ne)
  have ci : cruces (fun i j => C j i) := by
    intro i j ij
    simp only [jo,he]
    exact col (t i) (t j) (t.injective.ne ij.ne)
  obtain ⟨a,b,c,d,e',z⟩ := sizes
  let n := aux4 (g 0) (g 1) (g 2) (g 3) (g 4)
  have ok : valida4 C n := todas4 (g 0) a (g 1) b c
    (g 2) (hm (by decide : (1:I) ≤ 2)) d (g 3) (hm (by decide : (2:I) ≤ 3)) e'
    (g 4) z energy co ci
  obtain ⟨hp,hq,u⟩ := ok
  have p : Function.Injective (dig n 0) := fun {i j} e => hp i j e
  have q : Function.Injective (dig n 5) := fun {i j} e => hq i j e
  let ap := Equiv.ofBijective _ ⟨p,Finite.surjective_of_injective p⟩
  let aq := Equiv.ofBijective _ ⟨q,Finite.surjective_of_injective q⟩
  refine ⟨indice4 n,ap,aq.trans t,fun i j => ?_⟩
  exact (he (dig n 0 i) (dig n 5 j)).symm.trans (u i j)
end Auditoria112
#print axioms Auditoria112.cuatro
#check Auditoria112.cuatro
