import Suma20

namespace K63.Puro.Check20
open Finset OGraph
open scoped Classical
variable {V : Type} {D : OGraph V} {X : Finset V}

structure TypeAt (D : OGraph V) (a b c p q : V) : Prop where
  na : ¬ D.Adj a p
  nb : ¬ D.Adj b q
  nc : ¬ D.Adj c q
  cp : D.arc c p
  pb : D.arc p b
  aq : D.Adj a q

structure Spot (D : OGraph V) (a b c z p q : V) : Prop where
  az : ¬ D.Adj a z
  bz : ¬ D.Adj b z
  cz : ¬ D.Adj c z
  pq : ¬ D.Adj p q
  zp : D.arc z p
  zq : D.arc z q
  typ : TypeAt D a b c p q ∨ TypeAt D b c a p q ∨ TypeAt D c a b p q

structure Frame (D : OGraph V) (X : Finset V) (a b c z p q w r s u v y t : V) : Prop where
  ht : ¬ D.HasTT
  hn : D.NoIndepIn X 4
  cx : X.card = 13
  eq : X = {a,b,c,z,p,q,w,r,s,u,v,y,t}
  ab : D.arc a b
  bc : D.arc b c
  ca : D.arc c a
  Z : Spot D a b c z p q
  W : Spot D a b c w r s
  A : TypeAt D a b c u v
  B : TypeAt D c a b y t
  av : D.arc a v
  tc : D.arc t c
  uv : ¬ D.Adj u v
  yt : ¬ D.Adj y t
  ut : D.arc u t
  vy : D.arc v y
  vt : D.arc v t
  yu : ¬ D.arc y u

def labels (a b c z p q w r s u v y t : V) : ℕ → V
  | 0 => a | 1 => b | 2 => c | 3 => z | 4 => p | 5 => q | 6 => w
  | 7 => r | 8 => s | 9 => u | 10 => v | 11 => y | _ => t

namespace Frame
variable {a b c z p q w r s u v y t : V}
    (P : Frame D X a b c z p q w r s u v y t)
include P

theorem swap : Frame D X a b c w r s z p q u v y t := by
  refine ⟨P.ht,P.hn,P.cx,?_,P.ab,P.bc,P.ca,P.W,P.Z,P.A,P.B,P.av,P.tc,
    P.uv,P.yt,P.ut,P.vy,P.vt,P.yu⟩
  rw [P.eq]
  ext i
  simp only [mem_insert,mem_singleton]
  tauto

theorem mark : Mark D X (labels a b c z p q w r s u v y t) := by
  let f := labels a b c z p q w r s u v y t
  have E : (range 13).image f = X := by
    rw [P.eq]
    have K : range 13 = ({0,1,2,3,4,5,6,7,8,9,10,11,12} : Finset ℕ) := by decide
    rw [K]
    simp only [image_insert,image_singleton]
    rfl
  have inj := card_image_iff.mp (show ((range 13).image f).card = (range 13).card by
    rw [E,P.cx,card_range])
  refine ⟨P.ht,P.hn,?_,fun i hi j hj h => inj (mem_range.mpr hi) (mem_range.mpr hj) h⟩
  intro i hi
  rw [←E]
  exact mem_image_of_mem f (mem_range.mpr hi)

omit P in
private theorem saturated {f : ℕ → V} (Q : Mark D X f)
    (i j k l : ℕ) (H : i < j ∧ j < k ∧ k < l ∧ l < 13)
    (Y : Finset V) (bnd : Y.card ≤ 3) (a : f i ∈ Y) (b : f j ∈ Y)
    (c : f k ∈ Y) (d : f l ∈ Y) : False := by
  have ne {i j : ℕ} (a : i < j) (b : j < 13) : f i ≠ f j :=
    fun e => (Nat.ne_of_lt a) (Q.inj i (by omega) j b e)
  have bd := (card_le_card (insert_subset a (insert_subset b
    (insert_subset c (singleton_subset_iff.mpr d))))).trans bnd
  rw [card_insert_of_notMem,card_insert_of_notMem,card_pair (ne H.2.2.1 H.2.2.2)] at bd
  · omega
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne (by omega) (by omega),ne (by omega) (by omega)⟩
  · simp only [mem_insert,mem_singleton,not_or]
    exact ⟨ne (by omega) (by omega),ne (by omega) (by omega),ne (by omega) (by omega)⟩

private theorem close0 (Z : TypeAt D a b c p q) (W : TypeAt D a b c r s) : False := by
  have K := P.mark
  have h := (local_bounds P.ht P.hn forces_3_9 (K.xy 2 (by decide))).1
  exact saturated K 0 4 7 9 (by decide) _ h
    (mem_outIn.mpr ⟨K.xy 0 (by decide),P.ca⟩) (mem_outIn.mpr ⟨K.xy 4 (by decide),Z.cp⟩)
    (mem_outIn.mpr ⟨K.xy 7 (by decide),W.cp⟩) (mem_outIn.mpr ⟨K.xy 9 (by decide),P.A.cp⟩)
private theorem close1 (Z : TypeAt D b c a p q) (W : TypeAt D b c a r s) : False := by
  have K := P.mark
  have h := (local_bounds P.ht P.hn forces_3_9 (K.xy 0 (by decide))).1
  exact saturated K 1 4 7 10 (by decide) _ h
    (mem_outIn.mpr ⟨K.xy 1 (by decide),P.ab⟩) (mem_outIn.mpr ⟨K.xy 4 (by decide),Z.cp⟩)
    (mem_outIn.mpr ⟨K.xy 7 (by decide),W.cp⟩) (mem_outIn.mpr ⟨K.xy 10 (by decide),P.av⟩)
private theorem close2 (Z : TypeAt D c a b p q) (W : TypeAt D c a b r s) : False := by
  have K := P.mark
  have h := (local_bounds P.ht P.hn forces_3_9 (K.xy 1 (by decide))).1
  exact saturated K 2 4 7 11 (by decide) _ h
    (mem_outIn.mpr ⟨K.xy 2 (by decide),P.bc⟩) (mem_outIn.mpr ⟨K.xy 4 (by decide),Z.cp⟩)
    (mem_outIn.mpr ⟨K.xy 7 (by decide),W.cp⟩) (mem_outIn.mpr ⟨K.xy 11 (by decide),P.B.cp⟩)

private theorem hit0 (Z : TypeAt D a b c p q) (W : TypeAt D b c a r s) :
    34 ≤ D.arcsIn X := by
  have K := P.mark
  have z0 : D.arc q a := by
    refine Z.aq.resolve_left fun h => ?_
    have cap := (local_bounds P.ht P.hn forces_3_9 (K.xy 0 (by decide))).1
    exact saturated K 1 5 7 10 (by decide) _ cap
      (mem_outIn.mpr ⟨K.xy 1 (by decide),P.ab⟩)
      (mem_outIn.mpr ⟨K.xy 5 (by decide),h⟩)
      (mem_outIn.mpr ⟨K.xy 7 (by decide),W.cp⟩)
      (mem_outIn.mpr ⟨K.xy 10 (by decide),P.av⟩)
  have w0 : D.arc b s := by
    refine W.aq.resolve_right fun h => ?_
    have cap := (local_bounds P.ht P.hn forces_3_9 (K.xy 1 (by decide))).2.1
    exact saturated K 0 4 8 9 (by decide) _ cap
      (mem_inIn.mpr ⟨K.xy 0 (by decide),P.ab⟩)
      (mem_inIn.mpr ⟨K.xy 4 (by decide),Z.pb⟩)
      (mem_inIn.mpr ⟨K.xy 8 (by decide),h⟩)
      (mem_inIn.mpr ⟨K.xy 9 (by decide),P.A.pb⟩)
  exact row0 K
    P.ab W.cp P.av P.bc w0 P.B.cp P.ca Z.cp
    P.A.cp P.Z.zp P.Z.zq Z.pb z0 P.W.zp P.W.zq W.pb
    P.A.pb P.ut P.vy P.vt P.B.pb P.tc P.Z.az Z.na
    P.W.az W.nc P.A.na P.B.nb P.Z.bz Z.nb W.na P.A.nb
    P.B.nc P.Z.cz Z.nc P.W.cz W.nb P.B.na P.Z.pq P.W.pq
    P.uv P.yt P.yu

private theorem hit1 (Z : TypeAt D b c a p q) (W : TypeAt D c a b r s) :
    34 ≤ D.arcsIn X := by
  have K := P.mark
  have z0 : D.arc q b := by
    refine Z.aq.resolve_left fun h => ?_
    have cap := (local_bounds P.ht P.hn forces_3_9 (K.xy 1 (by decide))).1
    exact saturated K 2 5 7 11 (by decide) _ cap
      (mem_outIn.mpr ⟨K.xy 2 (by decide),P.bc⟩)
      (mem_outIn.mpr ⟨K.xy 5 (by decide),h⟩)
      (mem_outIn.mpr ⟨K.xy 7 (by decide),W.cp⟩)
      (mem_outIn.mpr ⟨K.xy 11 (by decide),P.B.cp⟩)
  have w0 : D.arc c s := by
    refine W.aq.resolve_right fun h => ?_
    have cap := (local_bounds P.ht P.hn forces_3_9 (K.xy 2 (by decide))).2.1
    exact saturated K 1 4 8 12 (by decide) _ cap
      (mem_inIn.mpr ⟨K.xy 1 (by decide),P.bc⟩)
      (mem_inIn.mpr ⟨K.xy 4 (by decide),Z.pb⟩)
      (mem_inIn.mpr ⟨K.xy 8 (by decide),h⟩)
      (mem_inIn.mpr ⟨K.xy 12 (by decide),P.tc⟩)
  exact row1 K
    P.ab Z.cp P.av P.bc W.cp P.B.cp P.ca w0
    P.A.cp P.Z.zp P.Z.zq Z.pb z0 P.W.zp P.W.zq W.pb
    P.A.pb P.ut P.vy P.vt P.B.pb P.tc P.Z.az Z.nc
    P.W.az W.nb P.A.na P.B.nb P.Z.bz Z.na P.W.bz W.nc
    P.A.nb P.B.nc P.Z.cz Z.nb P.W.cz W.na P.A.nc P.B.na
    P.Z.pq P.W.pq P.uv P.yt P.yu

private theorem hit2 (Z : TypeAt D a b c p q) (W : TypeAt D c a b r s) :
    34 ≤ D.arcsIn X := by
  have K := P.mark
  have z0 : D.arc a q := by
    refine Z.aq.resolve_right fun h => ?_
    have cap := (local_bounds P.ht P.hn forces_3_9 (K.xy 0 (by decide))).2.1
    exact saturated K 2 5 7 11 (by decide) _ cap
      (mem_inIn.mpr ⟨K.xy 2 (by decide),P.ca⟩)
      (mem_inIn.mpr ⟨K.xy 5 (by decide),h⟩)
      (mem_inIn.mpr ⟨K.xy 7 (by decide),W.pb⟩)
      (mem_inIn.mpr ⟨K.xy 11 (by decide),P.B.pb⟩)
  have w0 : D.arc s c := by
    refine W.aq.resolve_left fun h => ?_
    have cap := (local_bounds P.ht P.hn forces_3_9 (K.xy 2 (by decide))).1
    exact saturated K 0 4 8 9 (by decide) _ cap
      (mem_outIn.mpr ⟨K.xy 0 (by decide),P.ca⟩)
      (mem_outIn.mpr ⟨K.xy 4 (by decide),Z.cp⟩)
      (mem_outIn.mpr ⟨K.xy 8 (by decide),h⟩)
      (mem_outIn.mpr ⟨K.xy 9 (by decide),P.A.cp⟩)
  exact row2 K
    P.ab z0 P.av P.bc W.cp P.B.cp P.ca Z.cp
    P.A.cp P.Z.zp P.Z.zq Z.pb P.W.zp P.W.zq W.pb w0
    P.A.pb P.ut P.vy P.vt P.B.pb P.tc P.Z.az Z.na
    P.W.az W.nb P.A.na P.B.nb P.Z.bz Z.nb P.W.bz W.nc
    P.A.nb P.B.nc P.Z.cz Z.nc P.W.cz W.na P.A.nc P.B.na
    P.Z.pq P.W.pq P.uv P.yt P.yu

theorem finish : 34 ≤ D.arcsIn X := by
  rcases P.Z.typ with x | x | x <;> rcases P.W.typ with y | y | y
  · exact (P.close0 x y).elim
  · exact P.hit0 x y
  · exact P.hit2 x y
  · exact P.swap.hit0 y x
  · exact (P.close1 x y).elim
  · exact P.hit1 x y
  · exact P.swap.hit2 y x
  · exact P.swap.hit1 y x
  · exact (P.close2 x y).elim

end Frame
end K63.Puro.Check20
