import ParejaRaiz
import Inversion

/- Una sola inversión, al final. Primero se optimiza entre los altos y
luego dentro del núcleo escogido. El desempate por traza depende de la rama. -/
namespace K63.Puro.Red31
open Finset OGraph
open scoped Classical
variable {V : Type} (D : OGraph V)
set_option maxHeartbeats 2400000

def Regular65 (U : Finset V) : Prop :=
  (∀ x ∈ U, D.degIn U x = 10) ∧ (∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x))

def Igualdad (U : Finset V) : Prop :=
  ∀ x ∈ U, cuentaFila D U x = 0 ∧ D.arcsIn (D.nonIn U x) = 65 ∧ dispersionRaiz D U x = 4

noncomputable def techoV (U : Finset V) : ℤ := if Igualdad D U then 4 else 2

def MinAlto (U : Finset V) (v : V) : Prop :=
  v ∈ U ∧ D.degIn U v = 10 ∧
  ∀ x ∈ U, D.degIn U x = 10 → D.arcsIn (D.nonIn U v) ≤ D.arcsIn (D.nonIn U x)

def MinInterno (X : Finset V) (w : V) : Prop :=
  w ∈ X ∧ ∀ z ∈ X, D.degIn X w ≤ D.degIn X z

def TresTres (X : Finset V) (w : V) : Prop :=
  (D.outIn X w).card = 3 ∧ (D.inIn X w).card = 3

def Prioridad (X : Finset V) (w : V) : Prop :=
  MinInterno D X w ∧ ((∃ z, MinInterno D X z ∧ TresTres D X z) → TresTres D X w)

def Regla (U : Finset V) (v w : V) : Prop :=
  MinAlto D U v ∧ Prioridad D (D.nonIn U v) w ∧
  (Regular65 D U → 0 ≤ cuentaFila D U v ∧ D.arcsIn (D.nonIn U v) = 65 ∧
    dispersionRaiz D U v ≤ 8 ∧ (Cortas D U → EleccionPar D U (techoV D U) v w))

private theorem minimo (S : Finset V) (hs : S.Nonempty) (f : V → ℕ) :
    ∃ x ∈ S, ∀ z ∈ S, f x ≤ f z := by
  let p : ℕ → Prop := fun n => ∃ x ∈ S, f x = n
  obtain ⟨a,ha⟩ := hs
  have hp : ∃ n, p n := ⟨f a,a,ha,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec hp
  exact ⟨x,hx,fun z hz => he.trans_le (Nat.find_min' hp ⟨z,hz,rfl⟩)⟩

private theorem interno (U : Finset V) (hu : U.card = 30) {v : V} (hv : v ∈ U)
    (d : D.degIn U v = 10) : ∃ w, Prioridad D (D.nonIn U v) w := by
  let X := D.nonIn U v
  by_cases b : ∃ w, MinInterno D X w ∧ TresTres D X w
  · obtain ⟨w,h,k⟩ := b
    exact ⟨w,h,fun _ => k⟩
  have card := unionDegree D U hv
  have hx : X.Nonempty := card_pos.mp (by dsimp [X]; omega)
  obtain ⟨w,hw,k⟩ := minimo X hx (D.degIn X)
  exact ⟨w,⟨hw,k⟩,fun h => False.elim (b h)⟩

theorem seleccion (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) : ∃ v w, Regla D U v w := by
  by_cases h : Regular65 D U
  · obtain ⟨reg,m⟩ := h
    by_cases c : Cortas D U
    · have p : ∃ v w, EleccionPar D U (techoV D U) v w := by
        unfold techoV
        split
        · exact parCuatro D U ht hn hu reg c m
        · exact parDosCon D U ht hn hu reg c m (by assumption)
      obtain ⟨v,w,p⟩ := p
      have q := p
      obtain ⟨hv,d,e,low,f,vb,_,hww,_,_,o,i,r⟩ := q
      have up : techoV D U ≤ 8 := by unfold techoV; split <;> decide
      exact ⟨v,w,⟨hv,d,low⟩,⟨⟨hww.1,r⟩,fun _ => ⟨o,i⟩⟩,
              fun _ => ⟨f,e,le_trans vb up,fun _ => p⟩⟩
    obtain ⟨v,hv,f,e,t⟩ := raizOcho D U ht hn hu reg m
    obtain ⟨w,hw⟩ := interno D U hu hv (reg v hv)
    exact ⟨v,w,⟨hv,reg v hv,fun z hz _ => e.trans_le (m z hz)⟩,hw,
      fun _ => ⟨f,e,t,fun hc => False.elim (c hc)⟩⟩
  let H := U.filter fun v => D.degIn U v = 10
  have pos : H.Nonempty := by
    rcases doce65 D U ht hn hu with ⟨v,hv,d,_⟩|t
    · exact ⟨v,mem_filter.mpr ⟨hv,d⟩⟩
    obtain ⟨v,hv⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 12) t)
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hv
    exact ⟨v,mem_filter.mpr ⟨h1,h2⟩⟩
  obtain ⟨v,hv,k⟩ := minimo H pos (fun v => D.arcsIn (D.nonIn U v))
  obtain ⟨hv,d⟩ := mem_filter.mp hv
  obtain ⟨w,hw⟩ := interno D U hu hv d
  exact ⟨v,w,⟨hv,d,fun z hz hdz => k z (mem_filter.mpr ⟨hz,hdz⟩)⟩,hw,fun r => False.elim (h r)⟩

theorem inv_par (U : Finset V) (b : ℤ) (v w : V) :
    EleccionPar (Check20.flip D) U b v w ↔ EleccionPar D U b v w := by
  simp only [EleccionPar,inv_deg,inv_non,inv_e,inv_fila,inv_disp,inv_pares,inv_DD,
    inv_cam,inv_out,inv_in]
  tauto

theorem inv_regla (U : Finset V) (v w : V) : Regla (Check20.flip D) U v w ↔ Regla D U v w := by
  have tt (X : Finset V) (x : V) : TresTres (Check20.flip D) X x ↔ TresTres D X x := by
    simp only [TresTres,inv_out,inv_in,and_comm]
  have te : techoV (Check20.flip D) U = techoV D U := by
    have eq : Igualdad (Check20.flip D) U ↔ Igualdad D U := by
      simp only [Igualdad,inv_fila,inv_e,inv_non,inv_disp]
    unfold techoV
    by_cases h : Igualdad D U
    · rw [ite_eq_left (eq.mpr h),ite_eq_left h]
    · rw [ite_eq_right (mt eq.mp h),ite_eq_right h]
  simp only [Regla,MinAlto,Prioridad,MinInterno,Regular65,tt,inv_deg,inv_non,inv_e,inv_fila,
    inv_disp,inv_cortas,te,inv_par]

/-- Si los semigrados son iguales, se pide un único desempate por código. -/
def Sentido (U : Finset V) (v w : V) (codigo : OGraph V → V → V → ℕ) : Prop :=
  let X := D.nonIn U v
  (D.inIn X w).card ≤ (D.outIn X w).card ∧
  ((D.inIn X w).card = (D.outIn X w).card → codigo D v w ≤ codigo (Check20.flip D) v w)

theorem eleccionUnica (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (codigo : OGraph V → V → V → ℕ) :
    ∃ v w G, Regla D U v w ∧ (G = D ∨ G = Check20.flip D) ∧
      ¬ G.HasTT ∧ G.NoIndepIn U 6 ∧ Regla G U v w ∧ Sentido G U v w codigo := by
  obtain ⟨v,w,p⟩ := seleccion D U ht hn hu
  by_cases a : Sentido D U v w codigo
  · exact ⟨v,w,D,p,Or.inl rfl,ht,hn,p,a⟩
  have f := inv_free D U 6 ht hn
  refine ⟨v,w,Check20.flip D,p,Or.inr rfl,f.1,f.2,(inv_regla D U v w).mpr p,?_⟩
  simp only [Sentido,inv_non,inv_in,inv_out,inv_inv] at a ⊢
  omega

/-- El mismo par sigue siendo admisible tras la inversión global. -/
theorem simultaneaC (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (m : ∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x))
    (codigo : OGraph V → V → V → ℕ) :
    ∃ v w G, (G = D ∨ G = Check20.flip D) ∧ ¬ G.HasTT ∧ G.NoIndepIn U 6 ∧
      EleccionPar D U (techoV D U) v w ∧ EleccionPar G U (techoV D U) v w ∧
      Sentido G U v w codigo ∧ codigo G v w ≤ codigo (Check20.flip G) v w := by
  obtain ⟨v,w,G,r,hg,a,b,_,s⟩ := eleccionUnica D U ht hn hu codigo
  have p := (r.2.2 ⟨reg,m⟩).2.2.2 c
  have k : EleccionPar G U (techoV D U) v w := by
    rcases hg with h | h
    · rwa [h]
    · rw [h]; exact (inv_par D U _ v w).mpr p
  refine ⟨v,w,G,hg,a,b,p,k,s,s.2 ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,o,i,_⟩ := k
  exact i.trans o.symm

theorem simultaneaDos (U : Finset V) (ht : ¬ D.HasTT) (hn : D.NoIndepIn U 6)
    (hu : U.card = 30) (reg : ∀ x ∈ U, D.degIn U x = 10)
    (c : Cortas D U) (m : ∀ x ∈ U, 65 ≤ D.arcsIn (D.nonIn U x))
    (h : ¬ Igualdad D U) (codigo : OGraph V → V → V → ℕ) :
    ∃ v w G, (G = D ∨ G = Check20.flip D) ∧ ¬ G.HasTT ∧ G.NoIndepIn U 6 ∧
      EleccionPar D U 2 v w ∧ EleccionPar G U 2 v w ∧
      Sentido G U v w codigo ∧ codigo G v w ≤ codigo (Check20.flip G) v w := by
  simpa only [techoV,ite_eq_right h] using simultaneaC D U ht hn hu reg c m codigo

end K63.Puro.Red31
#print axioms K63.Puro.Red31.eleccionUnica
#print axioms K63.Puro.Red31.simultaneaC
#print axioms K63.Puro.Red31.simultaneaDos
#check K63.Puro.Red31.eleccionUnica
#check K63.Puro.Red31.simultaneaDos
