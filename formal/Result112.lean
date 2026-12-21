import DiezSAT

/-!
The two external obligations refer to finite graph predicates. Neither a SAT
verdict nor the translation to DIMACS is an axiom of this development.
-/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical

abbrev Vertices112 := Fin 30

def NoFour112 : Prop :=
  ∀ (D : OGraph Vertices112) (v : Vertices112), ¬ CondicionesCuatro D univ v

def NoSix112 : Prop :=
  ∀ (D : OGraph Vertices112) (v w : Vertices112), ¬ CondicionesSAT D univ v w

/-- Reformulate the double non-neighbourhood in the regular case. -/
theorem commonCount112 (D : OGraph Vertices112)
    (reg : ∀ x ∈ (univ : Finset Vertices112), D.degIn univ x = 10)
    {v w : Vertices112} (hw : w ∈ D.nonIn univ v) :
    (D.nonIn (D.nonIn univ v) w).card = 8 + (D.nbIn univ v ∩ D.nbIn univ w).card := by
  obtain ⟨wu,_,nw⟩ := mem_nonIn.mp hw
  have := reg v (mem_univ v)
  have := reg w wu
  have := unionDegree D univ (mem_univ v)
  have := unionDegree D _ hw
  have hh : (D.nbIn univ v ∩ D.nbIn univ w).card + D.degIn (D.nonIn univ v) w = D.degIn univ w := by
    convert shared D univ nw using 1
    congr 3
    ext x
    simp
  have : (univ : Finset Vertices112).card = 30 := by simp [Vertices112]
  omega

/-- Conditional only on the two explicit groups of finite exclusions. -/
theorem commonFive112 (four : NoFour112) (six : NoSix112)
    (D : OGraph Vertices112) (ht : ¬ D.HasTT) (hn : D.NoIndepIn univ 6)
    (reg : Regular65 D univ) :
    ∃ v w : Vertices112, w ∈ D.nonIn univ v ∧ 5 ≤ (D.nbIn univ v ∩ D.nbIn univ w).card := by
  by_contra h
  have c : Cortas D univ := by
    intro v _ w hw
    have H := commonCount112 D reg.1 hw
    have a : ¬ 5 ≤ (D.nbIn univ v ∩ D.nbIn univ w).card := fun l => h ⟨v,w,hw,l⟩
    omega
  exact exclusionDiez D univ ht hn (by simp [Vertices112]) reg c (fun v _ => four D v) six

end K63.Puro.Red31
#print axioms K63.Puro.Red31.eleccionGlobal
#print axioms K63.Puro.Red31.diezSAT
#print axioms K63.Puro.Red31.commonCount112
#print axioms K63.Puro.Red31.commonFive112
#check K63.Puro.Red31.commonFive112
