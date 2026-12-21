import Nucleo31

namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
set_option maxHeartbeats 1600000

variable {V : Type} (D : OGraph V)

/-- No puede ocurrir grado ocho, ni siquiera si sus dos lados son desiguales. -/
theorem grados {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (v : V) (hv : v ∈ U) :
    9 ≤ D.degIn U v ∧ D.degIn U v ≤ 10 := by
  obtain ⟨ha,hb,hx,hs⟩ := local_bounds ht hn forces_5_23 hv
  have dv := D.degIn_eq U v
  refine ⟨?_,by omega⟩
  by_contra! h
  let X := D.nonIn U v
  have card : X.card = 22 := by unfold X; omega
  have nx := hn.nonIn hv
  have den := density22 D X ht nx card
  have cut (S : Finset V) (su : S ⊆ U) (si : D.IsIndep S) (sd : Disjoint S X) :
      2*X.card + 10*S.card ≤ D.between S X + 60 := by
    have := hn.card_lt su si
    have c := Direct.wide_cut D ht si sd
      (hn.mono (union_subset su (D.nonIn_subset U v))) nx (r:=5-S.card) (by omega)
    omega
  have ca := cut _ (D.outIn_subset U v) (isIndep_outIn ht _ _) (D.disjoint_outIn_nonIn U v)
  have cb := cut _ (D.inIn_subset U v) (isIndep_inIn ht _ _) (D.disjoint_inIn_nonIn U v)
  have cap (x : V) (h : x ∈ X) : D.degIn U x ≤ 10 := by
    obtain ⟨a,b,_⟩ := local_bounds ht hn forces_5_23 (D.nonIn_subset U v h)
    rw [D.degIn_eq]
    omega
  have high := sum_le_card_nsmul X (D.degIn U) 10 cap
  unfold X at high ca cb den card
  rw [D.sum_degIn_nonIn,D.between_self,smul_eq_mul] at high
  omega

noncomputable def bajos (U : Finset V) := U.filter fun x => D.degIn U x = 9

theorem suma {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (S : Finset V) (su : S ⊆ U) :
    (∑ x ∈ S, D.degIn U x) + (S ∩ bajos D U).card = S.card*10 := by
  have cond (x : V) (hx : x ∈ S) :
      D.degIn U x + (if x ∈ bajos D U then 1 else 0) = 10 := by
    have := grados D ht hn hu x (su hx)
    simp only [bajos,mem_filter,su hx,true_and]
    split_ifs <;> omega
  have eq := sum_congr rfl cond
  have filter : S.filter (fun x => x ∈ bajos D U) = S ∩ bajos D U := by ext; simp
  rwa [sum_add_distrib,← card_filter,filter,sum_const,smul_eq_mul] at eq

theorem cuenta {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) : 2*D.arcsIn U + (bajos D U).card = 310 := by
  have s := suma D ht hn hu U (Subset.refl _)
  have sb : bajos D U ⊆ U := filter_subset _ _
  rw [inter_eq_right.mpr sb,hu] at s
  change D.between U U + (bajos D U).card = 31*10 at s
  rwa [D.between_self] at s

/-- Escogemos el lado mayor A y el menor B sin presuponer la orientación. -/
structure Lado (D : OGraph V) (U : Finset V) (v : V) (A B : Finset V) : Prop where
  ia : D.IsIndep A
  ib : D.IsIndep B
  ca : A.card = 5
  cb : B.card = 4
  da : Disjoint A (D.nonIn U v)
  db : Disjoint B (D.nonIn U v)
  ab : Disjoint A B
  eq : D.nbIn U v = A ∪ B
  costA : D.arcsIn U = D.arcsIn (D.nonIn U v) + A.card +
    D.between A (D.nonIn U v) + (∑ x ∈ B, D.degIn U x)
  costB : D.arcsIn U = D.arcsIn (D.nonIn U v) + B.card +
    D.between B (D.nonIn U v) + (∑ x ∈ A, D.degIn U x)

theorem lados {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    {v : V} (hv : v ∈ bajos D U) : ∃ A B, Lado D U v A B := by
  obtain ⟨vu,dv⟩ := mem_filter.mp hv
  obtain ⟨a,b,_⟩ := local_bounds ht hn forces_5_23 vu
  have d : D.degIn U v = 9 := dv
  rw [D.degIn_eq] at d
  have ia := isIndep_outIn ht U v
  have ib := isIndep_inIn ht U v
  have da := D.disjoint_outIn_nonIn U v
  have db := D.disjoint_inIn_nonIn U v
  have ab : Disjoint (D.outIn U v) (D.inIn U v) := disjoint_left.mpr fun x h g =>
    D.asymm v x (mem_outIn.mp h).2 (mem_inIn.mp g).2
  have eq : D.nbIn U v = D.outIn U v ∪ D.inIn U v := by
    ext x
    simp only [mem_nbIn,mem_union,mem_outIn,mem_inIn,Adj]
    tauto
  obtain ⟨co,ci⟩ := cost D vu ht
  by_cases h : (D.outIn U v).card = 5
  · exact ⟨_,_,ia,ib,h,by omega,da,db,ab,eq,co,ci⟩
  · rw [union_comm] at eq
    exact ⟨_,_,ib,ia,by omega,by omega,db,da,ab.symm,eq,ci,co⟩

namespace Lado
variable {D} {U A B : Finset V} {v : V} (P : Lado D U v A B)
include P

theorem au : A ⊆ U := fun _ h => (mem_nbIn.mp (P.eq.symm ▸ mem_union_left B h)).1
theorem bu : B ⊆ U := fun _ h => (mem_nbIn.mp (P.eq.symm ▸ mem_union_right A h)).1

theorem cuentaBaja (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (hv : v ∈ bajos D U) :
    let X := D.nonIn U v
    let L := bajos D U
    77 ≤ D.arcsIn X ∧
    32 ≤ D.between A X ∧ 22 ≤ D.between B X ∧
    154 ≤ D.arcsIn U + (B ∩ L).card ∧
    153 ≤ D.arcsIn U + (A ∩ L).card ∧
    2*D.arcsIn X + (X ∩ L).card ≤ 156 ∧
    D.between A X + D.between B X + 2*D.arcsIn X + (X ∩ L).card = 210 := by
  have vu : v ∈ U := (mem_filter.mp hv).1
  have dv : D.degIn U v = 9 := (mem_filter.mp hv).2
  have hx : (D.nonIn U v).card = 21 := by have := unionDegree D U vu; omega
  have nx := hn.nonIn vu
  have den := extra77 D _ ht nx hx fun Y ny =>
    ⟨mejora12 D Y ht ny, mejora14 D Y ht ny⟩
  have ca := P.ca
  have cb := P.cb
  have ca' := lemma2 ht P.ia P.da (by rw [ca]; exact hn.mono (union_subset P.au (D.nonIn_subset U v)))
  have cb' := cut_near D ht P.ib P.db (by rw [cb]; exact hn.mono (union_subset P.bu (D.nonIn_subset U v)))
    (by rw [cb]; exact nx)
  have sa := suma D ht hn hu A P.au
  have sb := suma D ht hn hu B P.bu
  have sx := suma D ht hn hu _ (D.nonIn_subset U v)
  rw [D.sum_degIn_nonIn,D.between_self] at sx
  have ct := congrArg (D.between · (D.nonIn U v)) P.eq
  rw [symm D (D.nbIn U v),symm D (A ∪ B)] at ct
  have ct' : D.between (D.nonIn U v) (D.nbIn U v) =
      D.between (D.nonIn U v) A + D.between (D.nonIn U v) B := ct.trans (sum_union P.ab)
  rw [symm D _ A,symm D _ B] at ct'
  have cp := splitNb D (U:=U) v (D.degIn (D.nonIn U v))
  change D.between (D.nonIn U v) (D.nbIn U v) =
    D.between (D.nonIn U v) (D.outIn U v) + D.between (D.nonIn U v) (D.inIn U v) at cp
  rw [symm D _ (D.outIn U v),symm D _ (D.inIn U v)] at cp
  have c1 := P.costA
  have c2 := P.costB
  dsimp only
  constructor <;> first | assumption | (repeat' apply And.intro) <;> omega

end Lado

theorem dos {U : Finset V} (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 31) (v w : V) (hv : v ∈ bajos D U) (hw : w ∈ bajos D U)
    (ne : w ≠ v) (na : ¬ D.Adj w v) :
    (D.nbIn U v ∩ D.nbIn U w).card ≤ 2 := by
  obtain ⟨_,_,P⟩ := lados D ht hn hv
  have h := P.cuentaBaja ht hn hu hv
  have vu : v ∈ U := (mem_filter.mp hv).1
  have wu : w ∈ U := (mem_filter.mp hw).1
  have dw : D.degIn U w = 9 := (mem_filter.mp hw).2
  have dv : D.degIn U v = 9 := (mem_filter.mp hv).2
  have hx : (D.nonIn U v).card = 21 := by have := unionDegree D U vu; omega
  have wx : w ∈ D.nonIn U v := mem_nonIn.mpr ⟨wu,ne,na⟩
  have n := card_pos.mpr ⟨w,mem_inter.mpr ⟨wx,hw⟩⟩
  have den : D.arcsIn (D.nonIn U v) = 77 := by dsimp only at h; omega
  have d := grado77 D _ ht (hn.nonIn vu) hx den w wx
  have eq := shared D U na
  omega

end K63.Puro.Red31
#print axioms K63.Puro.Red31.dos
