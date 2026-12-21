import Tipos20

namespace K63.Puro.Check20
open Finset OGraph
open scoped Classical
variable {V : Type} {D : OGraph V} {X M C G A B : Finset V}

structure Cycle (D : OGraph V) (M : Finset V) (a b c : V) : Prop where
  eq : M = {a,b,c}
  ab : D.arc a b
  bc : D.arc b c
  ca : D.arc c a

structure Double (D : OGraph V) (M P : Finset V) : Prop where
  c : P.card = 2
  i : D.IsIndep P
  hit : ∀ m ∈ M, ∃! x, x ∈ P ∧ D.Adj m x

structure Case (D : OGraph V) (X M C G A B : Finset V) (z w : V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn X 4
  cx : X.card = 13
  eq : X = M ∪ (insert z A) ∪ (insert w B) ∪ C ∪ G
  c : Double D M C
  d : Double D M G
  a : Double D M A
  b : Double D M B
  nz : ∀ m ∈ M, ¬ D.Adj m z
  nw : ∀ m ∈ M, ¬ D.Adj m w
  az : ∀ p ∈ A, D.arc z p
  bw : ∀ r ∈ B, D.arc w r
  dir : ∀ u ∈ C, ∀ y ∈ G, ¬ D.arc y u
  req : ∀ m ∈ M, ∀ u ∈ C, ∀ y ∈ G, ¬ D.Adj m u → ¬ D.Adj m y → D.arc u y

variable {a b c z w : V}

theorem Cycle.rot (K : Cycle D M a b c) : Cycle D M b c a := by
  refine ⟨?_,K.bc,K.ca,K.ab⟩
  rw [K.eq]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

private theorem typeAt {p q : V} (ht : ¬ D.HasTT) (bc : D.arc b c)
    (an : ¬ D.Adj a p) (bn : ¬ D.Adj b q) (cn : ¬ D.Adj c q)
    (bp : D.Adj b p) (cp : D.Adj c p) (aq : D.Adj a q) :
    TypeAt D a b c p q :=
  ⟨an,bn,cn,cp.resolve_right (fun k => ht (D.hasTT_of_in bc k bp)),
    bp.resolve_left (fun k => ht (D.hasTT_of_out bc k cp)),aq⟩

theorem Double.order (P : Double D M A) (ht : ¬ D.HasTT) (K : Cycle D M a b c) :
    ∃ p q, A = {p,q} ∧ ¬ D.Adj p q ∧
      (TypeAt D a b c p q ∨ TypeAt D b c a p q ∨ TypeAt D c a b p q) := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < A.card by rw [P.c]; decide)
  have e : A = {p,q} := by
    refine (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) ?_).symm
    rw [P.c,card_pair ne]
  have n : ¬ D.Adj p q := fun h => h.elim (P.i p hp q hq) (P.i q hq p hp)
  have n' : ¬ D.Adj q p := fun h => n ((D.adj_comm _ _).mp h)
  have e' : A = {q,p} := e.trans (pair_comm _ _)
  have hit (m : V) (hm : m ∈ M) :
      (D.Adj m p ∧ ¬ D.Adj m q) ∨ (D.Adj m q ∧ ¬ D.Adj m p) := by
    obtain ⟨x,⟨hx,h⟩,un⟩ := P.hit m hm
    rw [e,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl ⟨h,fun k => ne.symm (un q ⟨hq,k⟩)⟩
    · exact Or.inr ⟨h,fun k => ne (un p ⟨hp,k⟩)⟩
  rcases hit a (by rw [K.eq]; simp) with ⟨ap,an⟩ | ⟨aq,an⟩ <;>
    rcases hit b (by rw [K.eq]; simp) with ⟨bp,bn⟩ | ⟨bq,bn⟩ <;>
    rcases hit c (by rw [K.eq]; simp) with ⟨cp,cn⟩ | ⟨cq,cn⟩
  · exact (ht (D.hasTT_of_four (Or.inl K.ab) (Or.inr K.ca) ap (Or.inl K.bc) bp cp)).elim
  · exact ⟨p,q,e,n,Or.inr (Or.inr (typeAt ht K.ab cn an bn ap bp cq))⟩
  · exact ⟨p,q,e,n,Or.inr (Or.inl (typeAt ht K.ca bn cn an cp ap bq))⟩
  · exact ⟨q,p,e',n',Or.inl (typeAt ht K.bc an bn cn bq cq ap)⟩
  · exact ⟨p,q,e,n,Or.inl (typeAt ht K.bc an bn cn bp cp aq)⟩
  · exact ⟨q,p,e',n',Or.inr (Or.inl (typeAt ht K.ca bn cn an cq aq bp))⟩
  · exact ⟨q,p,e',n',Or.inr (Or.inr (typeAt ht K.ab cn an bn aq bq cp))⟩
  · exact (ht (D.hasTT_of_four (Or.inl K.ab) (Or.inr K.ca) aq (Or.inl K.bc) bq cq)).elim

namespace Case
variable (P : Case D X M C G A B z w)
include P

private theorem close {u v : V} (K : Cycle D M a b c) (ce : C = {u,v})
    (cn : ¬ D.Adj u v) (T : TypeAt D a b c u v) : 34 ≤ D.arcsIn X := by
  obtain ⟨p,q,ae,pq,ap⟩ := P.a.order P.ht K
  obtain ⟨r,s,be,rs,br⟩ := P.b.order P.ht K
  obtain ⟨y,t,de,yt,dt⟩ := P.d.order P.ht K
  have am : a ∈ M := by rw [K.eq]; simp
  have bm : b ∈ M := by rw [K.eq]; simp
  have cm : c ∈ M := by rw [K.eq]; simp
  have cu : u ∈ C := by rw [ce]; simp
  have cv : v ∈ C := by rw [ce]; simp
  have gy : y ∈ G := by rw [de]; simp
  have gt : t ∈ G := by rw [de]; simp
  rcases dt with W | W | W
  · have ar := P.req a am u cu y gy T.na W.na
    exact (P.ht (D.hasTT_of_out T.cp W.cp (Or.inl ar))).elim
  · have ar := P.req a am u cu t gt T.na W.nc
    exact (P.ht (D.hasTT_of_out T.pb ar W.aq)).elim
  have ut := P.req a am u cu t gt T.na W.nb
  have vy := P.req c cm v cv y gy T.nc W.na
  have vt := P.req b bm v cv t gt T.nb W.nc
  have av := T.aq.resolve_right (fun k => P.ht ⟨v,y,a,vy,W.pb,k⟩)
  have tc := W.aq.resolve_left (fun k => P.ht ⟨c,u,t,T.cp,ut,k⟩)
  have F : Frame D X a b c z p q w r s u v y t := by
    refine ⟨P.ht,P.hn,P.cx,?_,K.ab,K.bc,K.ca,?_,?_,T,W,av,tc,cn,yt,ut,vy,vt,
      P.dir u cu y gy⟩
    · rw [P.eq,K.eq,ae,be,ce,de]
      ext i
      simp only [mem_union,mem_insert,mem_singleton, or_assoc]
    · exact ⟨P.nz a am,P.nz b bm,P.nz c cm,pq,P.az p (by rw [ae]; simp),
        P.az q (by rw [ae]; simp),ap⟩
    · exact ⟨P.nw a am,P.nw b bm,P.nw c cm,rs,P.bw r (by rw [be]; simp),
        P.bw s (by rw [be]; simp),br⟩
  exact F.finish

theorem finish (K : Cycle D M a b c) : 34 ≤ D.arcsIn X := by
  obtain ⟨u,v,ce,cn,T⟩ := P.c.order P.ht K
  rcases T with t | t | t
  · exact P.close K ce cn t
  · exact P.close K.rot ce cn t
  · exact P.close K.rot.rot ce cn t

end Case

end K63.Puro.Check20
