import Regla
import Mathlib.Algebra.BigOperators.Fin
import Representacion
import Mathlib.Data.Fin.Tuple.Sort

/-! Estructura de cualquier enlace en la rama de igualdad simultánea.
La cota de sucesores y predecesores comunes se admite de forma explícita.
No se invierte el grafo ni se cambia la elección de raíz. -/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2400000

def PesosIgual (f : Fin 5 → ℕ) : Prop :=
  ∃ p : Equiv.Perm (Fin 5), f (p 0) = 2 ∧ f (p 1) = 3 ∧ f (p 2) = 3 ∧
    f (p 3) = 3 ∧ f (p 4) = 4

structure FormaIgual (H : Fin 5 → Fin 5 → Bool) : Prop where
  fila : ∀ i, 2 ≤ ∑ j, (H i j).toNat ∧ (∑ j, (H i j).toNat) ≤ 4
  col : ∀ j, 2 ≤ ∑ i, (H i j).toNat ∧ (∑ i, (H i j).toNat) ≤ 4
  sumaF : (∑ i, ∑ j, (H i j).toNat) = 15
  sumaC : (∑ j, ∑ i, (H i j).toNat) = 15
  energia : (∑ i, (((∑ j, (H i j).toNat : ℕ) : ℤ)-3)^2) +
    (∑ j, (((∑ i, (H i j).toNat : ℕ) : ℤ)-3)^2) = 4
  cruceF : ∀ i k, i ≠ k → (∑ j, (H i j && H k j).toNat) ≤ 2
  cruceC : ∀ j k, j ≠ k → (∑ i, (H i j && H i k).toNat) ≤ 2
  ordenF : PesosIgual (fun i => ∑ j, (H i j).toNat)
  ordenC : PesosIgual (fun j => ∑ i, (H i j).toNat)

private theorem cotaCruce (U : Finset V) (ht : ¬ D.HasTT) (v : V)
    (hs : ∀ x ∈ U, ∀ y ∈ D.nonIn U x, sal D U x y ≤ 2)
    (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Bool)
    (h : Enlace D U v a b (fun i j => H i j = true)) :
    ∀ i k, i ≠ k → (∑ j, (H i j && H k j).toNat) ≤ 2 := by
  obtain ⟨ia,ib,oa,ob,h⟩ := h
  intro i k ne
  obtain ⟨iu,vi⟩ := mem_outIn.mp ((oa (a i)).mpr ⟨i,rfl⟩)
  obtain ⟨ku,vk⟩ := mem_outIn.mp ((oa (a k)).mpr ⟨k,rfl⟩)
  have no : a k ∈ D.nonIn U (a i) := by
    refine mem_nonIn.mpr ⟨ku,fun e => ne (ia e.symm),?_⟩
    rintro (e|e)
    · exact ht ⟨v,a k,a i,vk,e,vi⟩
    · exact ht ⟨v,a i,a k,vi,e,vk⟩
  let S := univ.filter (fun j => (H i j && H k j) = true)
  have sub : S.image b ⊆ D.outIn U (a i) ∩ D.outIn U (a k) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have hu := (mem_inIn.mp ((ob (b j)).mpr ⟨j,rfl⟩)).1
    obtain ⟨t,s⟩ := Bool.and_eq_true _ _ |>.mp (mem_filter.mp hj).2
    exact mem_inter.mpr ⟨mem_outIn.mpr ⟨hu,(h i j).mp t⟩,mem_outIn.mpr ⟨hu,(h k j).mp s⟩⟩
  have cmp := card_le_card sub
  rw [card_image_of_injective S ib] at cmp
  have eq : S.card = ∑ j, (H i j && H k j).toNat := by
    unfold S
    rw [card_filter]
    refine sum_congr rfl fun j _ => ?_
    cases H i j <;> cases H k j <;> simp
  have lo := hs (a i) iu (a k) no
  unfold sal at lo
  omega

private theorem cruceSiete (H : Fin 5 → Fin 5 → Bool)
    (h : ∀ i k, i ≠ k → (∑ j, (H i j && H k j).toNat) ≤ 2)
    (i k : Fin 5) (ne : i ≠ k) :
    (∑ j, (H i j).toNat) + (∑ j, (H k j).toNat) ≤ 7 := by
  have p (j : Fin 5) (_ : j ∈ (univ : Finset (Fin 5))) :
      (H i j).toNat + (H k j).toNat ≤ 1 + (H i j && H k j).toNat := by
    cases H i j <;> cases H k j <;> decide
  have q := sum_le_sum p
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at q
  exact le_trans q (Nat.add_le_add_left (h i k ne) 5)

private theorem perfilesPeso (f : Fin 5 → ℕ) (h : ∀ i, 2 ≤ f i ∧ f i ≤ 4)
    (s : (∑ i, f i) = 15) (p : ∀ i k, i ≠ k → f i + f k ≤ 7) :
    (∑ i, ((f i:ℤ)-3)^2) = 0 ∨
    ((∑ i, ((f i:ℤ)-3)^2) = 2 ∧ PesosIgual f) := by
  let t := Tuple.sort f
  let g := f ∘ t
  have hm : Monotone g := Tuple.monotone_sort f
  have a : g 0 ≤ g 1 := hm (by decide : (0 : Fin 5) ≤ 1)
  have b : g 1 ≤ g 2 := hm (by decide : (1 : Fin 5) ≤ 2)
  have c : g 2 ≤ g 3 := hm (by decide : (2 : Fin 5) ≤ 3)
  have d : g 3 ≤ g 4 := hm (by decide : (3 : Fin 5) ≤ 4)
  have e : g 3 + g 4 ≤ 7 := p _ _ (t.injective.ne (by decide : (3 : Fin 5) ≠ 4))
  have l : g 4 ≤ 4 := (h _).2
  have tot : (∑ i, g i) = 15 := (Equiv.sum_comp t f).trans s
  rw [Fin.sum_univ_five] at tot
  have sq : (∑ i, ((g i:ℤ)-3)^2) = ∑ i, ((f i:ℤ)-3)^2 :=
    Equiv.sum_comp t (fun i => ((f i:ℤ)-3)^2)
  rw [Fin.sum_univ_five] at sq
  by_cases z : g 4 ≤ 3
  · left
    rw [← sq, show g 0 = 3 by omega, show g 1 = 3 by omega, show g 2 = 3 by omega,
      show g 3 = 3 by omega, show g 4 = 3 by omega]
    decide
  · right
    have pattern : g 0 = 2 ∧ g 1 = 3 ∧ g 2 = 3 ∧ g 3 = 3 ∧ g 4 = 4 := by omega
    refine ⟨?_,t,pattern⟩
    obtain ⟨m,n,o,p',q⟩ := pattern
    rw [← sq,m,n,o,p',q]
    decide

private theorem listarIgual (S : Finset V) (h : S.card = 5) :
    ∃ a : Fin 5 → V, Function.Injective a ∧ ∀ x, x ∈ S ↔ ∃ i, a i = x := by
  let e : Fin 5 ≃ S := (Finset.equivFinOfCardEq h).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  · rintro ⟨i,rfl⟩
    exact (e i).property

private theorem sumaListaIgual {M : Type} [AddCommMonoid M] (S : Finset V) (a : Fin 5 → V)
    (inj : Function.Injective a) (sur : ∀ x, x ∈ S ↔ ∃ i, a i = x) (f : V → M) :
    (∑ x ∈ S, f x) = ∑ i : Fin 5, f (a i) := by
  have eq : S = univ.image a := by ext x; simp [sur x]
  rw [eq,sum_image (fun _ _ _ _ h => inj h)]

private theorem sumaDosIgual (U : Finset V) (v : V) (a b : Fin 5 → V)
    (H : Fin 5 → Fin 5 → Bool) (h : Enlace D U v a b (fun i j => H i j = true))
    (f : V → ℤ) :
    (∑ w ∈ D.nbIn U v, f w) = (∑ i : Fin 5, f (a i)) + ∑ j : Fin 5, f (b j) := by
  have eq : D.nbIn U v = D.outIn U v ∪ D.inIn U v := by
    ext x
    simp only [mem_nbIn, mem_union, mem_outIn, mem_inIn, Adj]
    tauto
  have dis : Disjoint (D.outIn U v) (D.inIn U v) :=
    disjoint_left.mpr fun x hx hy => D.asymm v x (mem_outIn.mp hx).2 (mem_inIn.mp hy).2
  obtain ⟨ia,ib,oa,ob,_⟩ := h
  rw [eq,sum_union dis,sumaListaIgual _ a ia oa,sumaListaIgual _ b ib ob]

/-- Los dos semivecindarios del mismo v dan sendas listas de pesos
2,3,3,3,4. Las intersecciones de dos filas distintas y las de dos
columnas distintas tienen tamaño a lo sumo dos. -/
theorem formaDeIgualdad (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (eq : Igualdad D U)
    (hs : ∀ x ∈ U, ∀ y ∈ D.nonIn U x, sal D U x y ≤ 2 ∧ ent D U x y ≤ 2)
    {v : V} (hv : v ∈ U) (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Bool)
    (h : Enlace D U v a b (fun i j => H i j = true)) : FormaIgual H := by
  obtain ⟨_,e,q⟩ := eq v hv
  let f (i : Fin 5) : ℕ := ∑ j, (H i j).toNat
  let g (j : Fin 5) : ℕ := ∑ i, (H i j).toNat
  have ra (i : Fin 5) : multiplicidadArco D U v (a i) = (f i:ℤ) := by
    rw [multiplicidadFila D U v ht a b H h]
    exact (castSumaM _ _).symm
  have rb (j : Fin 5) : multiplicidadArco D U v (b j) = (g j:ℤ) := by
    rw [multiplicidadColumna D U v ht a b H h]
    exact (castSumaM _ _).symm
  have t := entreDosCuatro D U ht hn hu reg hv e q.le
  have tf (i : Fin 5) : 2 ≤ f i ∧ f i ≤ 4 := by
    obtain ⟨iu,vi⟩ := mem_outIn.mp ((h.2.2.1 (a i)).mpr ⟨i,rfl⟩)
    have z := t (a i) (mem_nbIn.mpr ⟨iu,Or.inr vi⟩)
    rw [ra] at z
    omega
  have tg (j : Fin 5) : 2 ≤ g j ∧ g j ≤ 4 := by
    obtain ⟨ju,jv⟩ := mem_inIn.mp ((h.2.2.2.1 (b j)).mpr ⟨j,rfl⟩)
    have z := t (b j) (mem_nbIn.mpr ⟨ju,Or.inl jv⟩)
    rw [rb] at z
    omega
  have z := desviacionesCero D U ht hn hu reg hv e
  rw [sumaDosIgual D U v a b H h] at z
  simp only [ra,rb,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  rw [← castSumaM,← castSumaM] at z
  have comm : (∑ i, f i) = ∑ j, g j := by unfold f g; rw [sum_comm]
  have sf : (∑ i, f i) = 15 := by omega
  have sg : (∑ j, g j) = 15 := comm.symm.trans sf
  rw [dispersionRaiz,sumaDosIgual D U v a b H h] at q
  simp only [ra,rb] at q
  have cf := cotaCruce D U ht v (fun x hx y hy => (hs x hx y hy).1) a b H h
  have cc := cotaCruce (Check20.flip D) U (inv_free D U 6 ht hn).1 v
    (by simp only [inv_non,inv_sal]; exact fun x hx y hy => (hs x hx y hy).2)
    b a (fun i j => H j i) (transpone D U v a b _ h)
  have of' := perfilesPeso f tf sf (cruceSiete H cf)
  have og := perfilesPeso g tg sg (cruceSiete (fun i j => H j i) cc)
  rcases of' with zero|⟨hf,of'⟩
  · rcases og with z|⟨z,_⟩ <;> omega
  rcases og with z|⟨_,og⟩
  · omega
  exact ⟨tf,tg,sf,sg,q,cf,cc,of',og⟩

/-- Existe tal matriz antes de elegir la numeración de sus filas y columnas. -/
theorem enlaceIgual (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (eq : Igualdad D U)
    (hs : ∀ x ∈ U, ∀ y ∈ D.nonIn U x, sal D U x y ≤ 2 ∧ ent D U x y ≤ 2)
    {v : V} (hv : v ∈ U) :
    ∃ (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Bool),
      Enlace D U v a b (fun i j => H i j = true) ∧ FormaIgual H := by
  have d := reg v hv
  rw [D.degIn_eq] at d
  obtain ⟨_,_,_,_⟩ := local_bounds ht hn forces_5_23 hv
  obtain ⟨a,ia,oa⟩ := listarIgual (D.outIn U v) (by omega)
  obtain ⟨b,ib,ob⟩ := listarIgual (D.inIn U v) (by omega)
  let H (i j : Fin 5) : Bool := decide (D.arc (a i) (b j))
  have h : Enlace D U v a b (fun i j => H i j = true) :=
    ⟨ia,ib,oa,ob,fun i j => by simp [H]⟩
  exact ⟨a,b,H,h,formaDeIgualdad D U ht hn hu reg eq hs hv a b H h⟩

def PesosOrdenados (f : Fin 5 → ℕ) : Prop :=
  f 0 = 2 ∧ f 1 = 3 ∧ f 2 = 3 ∧ f 3 = 3 ∧ f 4 = 4

/-- La ordenación simultánea de filas y columnas no cambia la raíz. -/
theorem enlaceIgualOrdenado (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (eq : Igualdad D U)
    (hs : ∀ x ∈ U, ∀ y ∈ D.nonIn U x, sal D U x y ≤ 2 ∧ ent D U x y ≤ 2)
    {v : V} (hv : v ∈ U) :
    ∃ (a b : Fin 5 → V) (H : Fin 5 → Fin 5 → Bool),
      Enlace D U v a b (fun i j => H i j = true) ∧ FormaIgual H ∧
      PesosOrdenados (fun i => ∑ j, (H i j).toNat) ∧
      PesosOrdenados (fun j => ∑ i, (H i j).toNat) := by
  obtain ⟨a,b,H,h,t⟩ := enlaceIgual D U ht hn hu reg eq hs hv
  obtain ⟨p,hp⟩ := t.ordenF
  obtain ⟨q,hq⟩ := t.ordenC
  let G (i j : Fin 5) := H (p i) (q j)
  have he : Enlace D U v (a ∘ p) (b ∘ q) (fun i j => G i j = true) := by
    obtain ⟨ia,ib,oa,ob,ab⟩ := h
    refine ⟨ia.comp p.injective,ib.comp q.injective,?_,?_,fun i j => ab (p i) (q j)⟩
    · intro x
      rw [oa]
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨p.symm i,congrArg a (p.apply_symm_apply i)⟩
      · rintro ⟨i,rfl⟩
        exact ⟨p i,rfl⟩
    · intro x
      rw [ob]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨q.symm j,congrArg b (q.apply_symm_apply j)⟩
      · rintro ⟨j,rfl⟩
        exact ⟨q j,rfl⟩
  refine ⟨a ∘ p,b ∘ q,G,he,formaDeIgualdad D U ht hn hu reg eq hs hv _ _ G he,?_,?_⟩
  · have u (i : Fin 5) : (∑ j, (G i j).toNat) = ∑ j, (H (p i) j).toNat :=
      Equiv.sum_comp q (fun j => (H (p i) j).toNat)
    simp only [PesosOrdenados,u]
    exact hp
  · have u (j : Fin 5) : (∑ i, (G i j).toNat) = ∑ i, (H i (q j)).toNat :=
      Equiv.sum_comp p (fun i => (H i (q j)).toNat)
    simp only [PesosOrdenados,u]
    exact hq

end K63.Puro.Red31
#print axioms K63.Puro.Red31.formaDeIgualdad
#print axioms K63.Puro.Red31.enlaceIgual
#print axioms K63.Puro.Red31.enlaceIgualOrdenado
#check K63.Puro.Red31.enlaceIgualOrdenado
