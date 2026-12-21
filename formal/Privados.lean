import Quadratic

/-!
Si se conservan todos los vértices de S salvo s, se puede añadir un independiente
formado por vértices sin vecinos en S y por vértices cuyo único vecino en S es s.
Esto permite aplicar la desigualdad de corte entre esos dos conjuntos.
-/

namespace K63.Extra

open Finset OGraph
open scoped Classical

variable {V : Type} (D : OGraph V)

/-- Vértices de X sin vecinos en S. -/
noncomputable def blancos (S X : Finset V) : Finset V :=
  X.filter fun x => D.degIn S x = 0

/-- Vértices de X cuyo único vecino en S es s, cuando s pertenece a S. -/
noncomputable def privados (S X : Finset V) (s : V) : Finset V :=
  X.filter fun x => D.degIn S x = 1 ∧ D.Adj s x

private theorem extend {S X A T : Finset V} {n t : ℕ} (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) n)
    (ha : A ⊆ S) (ht : T ⊆ X) (hc : A.card + t = n)
    (none : ∀ a ∈ A, ∀ x ∈ T, ¬ D.Adj a x) : D.NoIndepIn T t := by
  intro B hb hcard ind
  have bx := hb.trans ht
  have ab := disjoint_of_subset_left ha (disjoint_of_subset_right bx hd)
  apply hn (A ∪ B) (union_subset_union ha bx)
    (by rw [card_union_of_disjoint ab,hcard,hc])
  intro a ha' b hb' arc
  rcases mem_union.mp ha' with h|h <;> rcases mem_union.mp hb' with g|g
  · exact hi a (ha h) b (ha g) arc
  · exact none a h b (hb g) (Or.inl arc)
  · exact none b g a (hb h) (Or.inr arc)
  · exact ind a h b g arc

private theorem zero {S X : Finset V} {x a : V} (ha : a ∈ S)
    (hx : x ∈ blancos D S X) : ¬ D.Adj a x := by
  intro hax
  have h : a ∈ D.nbIn S x := mem_nbIn.mpr ⟨ha,hax⟩
  have hz : (D.nbIn S x).card = 0 := (mem_filter.mp hx).2
  exact (card_pos.mpr ⟨a,h⟩).ne' hz

/-- Se puede añadir S entero a cualquier independiente de los blancos. -/
theorem libreZ {S X : Finset V} {p r : ℕ} (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (p+1))
    (hr : S.card + r = p) : D.NoIndepIn (blancos D S X) (r+1) :=
  extend D hi hd hn (Subset.refl _) (filter_subset _ _) (by omega)
    fun _ ha _ hx => zero D ha hx

/-- Cuando también se usan los privados de s, basta quitar s de S. -/
theorem librePZ {S X : Finset V} {p r : ℕ} (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (p+1))
    (hr : S.card + r = p) (s : V) (hs : s ∈ S) :
    D.NoIndepIn (privados D S X s ∪ blancos D S X) (r+2) := by
  refine extend D hi hd hn (erase_subset s S)
    (union_subset (filter_subset _ _) (filter_subset _ _))
    (by rw [card_erase_of_mem hs]; have := card_pos.mpr ⟨s,hs⟩; omega) ?_
  intro a ha x hx
  obtain ⟨ne,ha⟩ := mem_erase.mp ha
  rcases mem_union.mp hx with hx|hx
  · intro hax
    obtain ⟨_,h1,hsx⟩ := mem_filter.mp hx
    have ax : a ∈ D.nbIn S x := mem_nbIn.mpr ⟨ha,hax⟩
    have sx : s ∈ D.nbIn S x := mem_nbIn.mpr ⟨hs,hsx⟩
    exact ne (card_le_one_iff.mp h1.le ax sx)
  · exact zero D ha hx

/-- La suma de los cortes de los dos semivecindarios de s dentro de sus
privados da una cota que conserva el número de contactos con los blancos. -/
theorem cortePrivados {S X : Finset V} {p r : ℕ} (ht : ¬ D.HasTT) (hi : D.IsIndep S)
    (hd : Disjoint S X) (hn : D.NoIndepIn (S ∪ X) (p+1))
    (hr : S.card + r = p) (s : V) (hs : s ∈ S) :
    4*(blancos D S X).card + 2*(r+1)*(privados D S X s).card ≤
      D.between (privados D S X s) (blancos D S X) + 4*(r+1)*(r+2) := by
  let Z := blancos D S X
  let P := privados D S X s
  let A := D.outIn P s
  let B := D.inIn P s
  have nz : D.NoIndepIn Z (r+1) := libreZ D hi hd hn hr
  have np : D.NoIndepIn (P ∪ Z) (r+2) := librePZ D hi hd hn hr s hs
  have dis : Disjoint P Z := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have a : D.degIn S x = 1 := (mem_filter.mp hx).2.1
    have b : D.degIn S x = 0 := (mem_filter.mp hy).2
    omega
  have cut (T : Finset V) (sub : T ⊆ P) (ind : D.IsIndep T) :
      2*Z.card + 2*(r+1)*T.card ≤ D.between T Z + 2*(r+1)*(r+2) := by
    have tn := np.mono (union_subset_union sub (Subset.refl Z))
    have tl := tn.card_lt subset_union_left ind
    let d := r+1-T.card
    have eq : T.card + d = r+1 := by unfold d; omega
    have hh := Direct.wide_cut D ht ind (disjoint_of_subset_left sub dis) tn nz eq
    have mul := congrArg (fun x : ℕ => 2*(r+1)*x)
      (show T.card + (d+1) = r+2 by omega)
    rw [Nat.mul_add] at mul
    omega
  have ca := cut A (D.outIn_subset P s) (isIndep_outIn ht P s)
  have cb := cut B (D.inIn_subset P s) (isIndep_inIn ht P s)
  have ab : Disjoint A B := disjoint_left.mpr fun x hx hy =>
    D.asymm s x (mem_outIn.mp hx).2 (mem_inIn.mp hy).2
  have parts : P = A ∪ B := by
    apply Subset.antisymm _ (union_subset (D.outIn_subset P s) (D.inIn_subset P s))
    intro x hx
    rcases (mem_filter.mp hx).2.2 with h|h
    · exact mem_union_left _ (mem_outIn.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_inIn.mpr ⟨hx,h⟩)
  have split : D.between P Z = D.between A Z + D.between B Z := by
    rw [parts,Puro.symm D (A ∪ B) Z,Puro.symm D A Z,Puro.symm D B Z]
    exact sum_union ab
  change 4*Z.card + 2*(r+1)*P.card ≤ D.between P Z + 4*(r+1)*(r+2)
  rw [split,parts,card_union_of_disjoint ab,Nat.mul_add (2*(r+1)) A.card B.card]
  linarith only [ca,cb]

end K63.Extra

#print axioms K63.Extra.libreZ
#print axioms K63.Extra.cortePrivados
