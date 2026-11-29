import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2931.Reference

def WallOK (kind : Fin 4) (d : ℤ) : Prop :=
  if kind=0 then d.natAbs≤1 else if kind=1 then d.natAbs=1 else if kind=2 then d=1 else d=0

def Links {N q : ℕ} (a b : Fin q → Fin N) (kind : Fin q → Fin 4) (x y : Fin N) : Prop :=
  ∃ e, kind e ≠ 0 ∧ ((a e=x ∧ b e=y) ∨ (a e=y ∧ b e=x))

structure Network (n r N q : ℕ) where
  source : Fin N
  port : Fin n → Fin N
  tail : Fin q → Fin N
  head : Fin q → Fin N
  kind : Fin q → Fin 4
  group : Fin N → Fin (r+1)
  inj : Function.Injective port
  offSource : ∀ i, port i ≠ source
  sourceGroup : group source=0
  portGroup : ∀ i, group (port i)=0
  components : ∀ x y, Relation.ReflTransGen (Links tail head kind) x y ↔ group x=group y

namespace Network

variable {n r N q : ℕ}

def diff (G : Network n r N q) (h : Fin N → ℤ) (e : Fin q) : ℤ :=
  h (G.head e)-h (G.tail e)

def cost (G : Network n r N q) (toll : Fin q → ℤ → ℕ) (h : Fin N → ℤ) : ℕ :=
  ∑ e : Fin q, toll e (G.diff h e)

structure Fit (G : Network n r N q) (S : Finset (Fin n)) (h : Fin N → ℤ) : Prop where
  anchor : h G.source=0
  ports : ∀ i, h (G.port i)=(if i∈S then 2 else 0)
  range : ∀ x, -(2:ℤ)≤h x ∧ h x≤2
  walls : ∀ e, WallOK (G.kind e) (G.diff h e)

end Network

def riseStep (u v : Fin 3) : ℤ := if (u.val+1) % 3=v.val then 1 else -1

def Winding (f : ℕ→Fin 3) (z : ℤ) : Prop :=
  f 0=0 ∧ f 12=0 ∧ (∀ t<12, f t≠f (t+1)) ∧
    (∑ t ∈ Finset.range 12, riseStep (f t) (f (t+1)))=6*z

private def word (k : Fin 5) (t : ℕ) : Fin 3 :=
  Fin.ofNat 3 (if t≤3*k.val then t else 6*k.val+36-t)

private theorem word_ok : ∀ k : Fin 5,
    word k 0=0 ∧ word k 12=0 ∧
    (∀ t : Fin 12, word k t.val≠word k (t.val+1)) ∧
    (∑ t ∈ Finset.range 12, riseStep (word k t) (word k (t+1)))=6*((k.val:ℤ)-2) := by
  decide +kernel

theorem winding_iff (z : ℤ) : (∃ f, Winding f z) ↔ -(2:ℤ)≤z ∧ z≤2 := by
  constructor
  · rintro ⟨f,_,_,_,sum⟩
    have unit (t : ℕ) : -(1:ℤ)≤riseStep (f t) (f (t+1)) ∧ riseStep (f t) (f (t+1))≤1 := by
      unfold riseStep
      split <;> norm_num
    have lo := Finset.sum_le_sum (s:=Finset.range 12) (fun t _ => (unit t).1)
    have hi := Finset.sum_le_sum (s:=Finset.range 12) (fun t _ => (unit t).2)
    rw [sum] at lo hi
    norm_num at lo hi
    omega
  · intro ⟨lo,hi⟩
    let k : Fin 5 := ⟨(z+2).toNat,by omega⟩
    have value : (k.val:ℤ)-2=z := by dsimp [k]; omega
    obtain ⟨s,t,proper,total⟩ := word_ok k
    exact ⟨word k,s,t,fun u hu => proper ⟨u,hu⟩,value ▸ total⟩

theorem wall_range {kind : Fin 4} {d : ℤ} (ok : WallOK kind d) : (-1:ℤ)≤d ∧ d≤1 := by
  unfold WallOK at ok
  split_ifs at ok <;> omega

theorem wall_parity {kind : Fin 4} {d e : ℤ} (nonzero : kind≠0)
    (left : WallOK kind d) (right : WallOK kind e) : (d-e) % 2=0 := by
  by_cases one : kind=1
  · simp only [WallOK,ite_eq_right nonzero,ite_eq_left one] at left right
    omega
  · by_cases two : kind=2
    · simp only [WallOK,ite_eq_right nonzero,ite_eq_right one,ite_eq_left two] at left right
      omega
    · simp only [WallOK,ite_eq_right nonzero,ite_eq_right one,ite_eq_right two] at left right
      omega

namespace Network

variable {n r N q : ℕ} (G : Network n r N q)

def SameParity (h k : Fin N → ℤ) : Prop := ∀ x, (h x-k x) % 2=0

private theorem parity_eq_of_link {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (link : Links G.tail G.head G.kind x y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  obtain ⟨e,positive,endpoints⟩ := link
  have even := wall_parity positive (hf.walls e) (kf.walls e)
  dsimp [diff] at even
  rcases endpoints with ⟨first,second⟩ | ⟨first,second⟩ <;>
    rw [first,second] at even <;> omega

theorem parity_eq_of_group {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) {x y : Fin N}
    (same : G.group x=G.group y) : (h x-k x) % 2 = (h y-k y) % 2 := by
  have path := (G.components x y).mpr same
  clear same
  induction path with
  | refl => rfl
  | tail _ edge ih => exact ih.trans (G.parity_eq_of_link hf kf edge)

noncomputable def representative (j : Fin r) : Fin N := by
  classical
  exact if p : ∃ x, G.group x=j.succ then Classical.choose p else G.source

theorem representative_group (j : Fin r) (live : ∃ x, G.group x=j.succ) :
    G.group (G.representative j)=j.succ := by
  unfold representative
  rw [dite_eq_left live]
  exact Classical.choose_spec live

noncomputable def mode (h : Fin N→ℤ) (j : Fin r) : Bool :=
  decide (h (G.representative j) % 2=1)

theorem sameParity_of_mode {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (equal : G.mode h=G.mode k) : SameParity h k := by
  intro x
  have groupProof (g : Fin (r+1)) (atGroup : G.group x=g) : (h x-k x) % 2=0 := by
    revert atGroup
    refine Fin.cases ?_ (fun j => ?_) g
    · intro atZero
      have h := G.parity_eq_of_group hf kf (atZero.trans G.sourceGroup.symm)
      simpa only [hf.anchor,kf.anchor,sub_self,Int.zero_emod] using h
    · intro atGroup
      have eq := G.parity_eq_of_group hf kf
        (atGroup.trans (G.representative_group j ⟨x,atGroup⟩).symm)
      rw [eq]
      let y := G.representative j
      have bits := congrFun equal j
      change decide (h y % 2=1)=decide (k y % 2=1) at bits
      change (h y-k y) % 2=0
      by_cases hit : h y % 2=1
      · have hit' : k y % 2=1 := of_decide_eq_true (bits.symm.trans (decide_eq_true hit))
        omega
      · have hit' : k y % 2≠1 := fun p => hit (of_decide_eq_true (bits.trans (decide_eq_true p)))
        omega
  exact groupProof (G.group x) rfl

private theorem wall_order {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (h (G.tail e)≤k (G.tail e) ∧ h (G.head e)≤k (G.head e)) ∨
      (k (G.tail e)≤h (G.tail e) ∧ k (G.head e)≤h (G.head e)) := by
  have prev := even (G.tail e)
  have next := even (G.head e)
  have left := wall_range (hf.walls e)
  have right := wall_range (kf.walls e)
  dsimp [diff] at left right
  omega

def meetHeight (h k : Fin N→ℤ) (x : Fin N) : ℤ := min (h x) (k x)
def joinHeight (h k : Fin N→ℤ) (x : Fin N) : ℤ := max (h x) (k x)

private theorem wall_reorder {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (e : Fin q) :
    (G.diff (meetHeight h k) e=G.diff h e ∧ G.diff (joinHeight h k) e=G.diff k e) ∨
      (G.diff (meetHeight h k) e=G.diff k e ∧ G.diff (joinHeight h k) e=G.diff h e) := by
  rcases G.wall_order hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inl (by simp only [diff,meetHeight,joinHeight,min_eq_left a,min_eq_left b,max_eq_right a,max_eq_right b, and_self])
  · exact Or.inr (by simp only [diff,meetHeight,joinHeight,min_eq_right a,min_eq_right b,max_eq_left a,max_eq_left b, and_self])

theorem meet_join_fit {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) :
    G.Fit (S∩T) (meetHeight h k) ∧ G.Fit (S∪T) (joinHeight h k) := by
  constructor
  · refine ⟨by simp [meetHeight,hf.anchor,kf.anchor],?_,?_,?_⟩
    · intro i
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [meetHeight,hf.ports,kf.ports,s,t]
    · intro x
      exact ⟨le_min (hf.range x).1 (kf.range x).1,(min_le_left ..).trans (hf.range x).2⟩
    · intro e
      rcases G.wall_reorder hf kf even e with ⟨equation,_⟩ | ⟨equation,_⟩
      · rw [equation]; exact hf.walls e
      · rw [equation]; exact kf.walls e
  · refine ⟨by simp [joinHeight,hf.anchor,kf.anchor],?_,?_,?_⟩
    · intro i
      by_cases s : i∈S <;> by_cases t : i∈T <;> simp [joinHeight,hf.ports,kf.ports,s,t]
    · intro x
      exact ⟨(hf.range x).1.trans (le_max_left ..),max_le (hf.range x).2 (kf.range x).2⟩
    · intro e
      rcases G.wall_reorder hf kf even e with ⟨_,equation⟩ | ⟨_,equation⟩
      · rw [equation]; exact kf.walls e
      · rw [equation]; exact hf.walls e

theorem meet_join_cost {S T : Finset (Fin n)} {h k : Fin N→ℤ}
    (hf : G.Fit S h) (kf : G.Fit T k) (even : SameParity h k) (toll : Fin q→ℤ→ℕ) :
    G.cost toll (meetHeight h k) + G.cost toll (joinHeight h k) = G.cost toll h + G.cost toll k := by
  unfold cost
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases G.wall_reorder hf kf even e with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  · rw [a,b,Nat.add_comm]

end Network
end PEqualNP.Outside.L_lib_2931.Reference
namespace PEqualNP.Outside.L_lib_2931.Reference.Upper

def atStage {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) (k : ℕ) : A :=
  if k=0 then a else if inside : k-1 < r then relay ⟨k-1,inside⟩ else b

@[simp] theorem at_start {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) :
    atStage a b relay 0=a := by simp [atStage]

@[simp] theorem at_end {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) :
    atStage a b relay (r+1)=b := by simp [atStage]

theorem at_relay {A : Type} {r : ℕ} (a b : A) (relay : Fin r→A) (k : Fin r) :
    atStage a b relay (k.val+1)=relay k := by simp [atStage,k.isLt]

def Neighbor (a b : ℤ) : Prop := (b-a).natAbs≤1

theorem neighbor_iff (a b : ℤ) : Neighbor a b ↔ -1≤b-a ∧ b-a≤1 := by
  unfold Neighbor
  omega

theorem same_even (a b : ℤ) (ha : a % 2=0) (hb : b % 2=0) (near : Neighbor a b) : a=b := by
  obtain ⟨one,two⟩ := (neighbor_iff a b).mp near
  omega

theorem even_path {r : ℕ} (a b : ℤ) (values : Fin r→ℤ)
    (ha : a % 2=0) (hb : b % 2=0) (evens : ∀ i, values i % 2=0)
    (close : ∀ k≤r, Neighbor (atStage a b values k) (atStage a b values (k+1))) :
    a=b := by
  have parity (i : ℕ) : atStage a b values i % 2=0 := by
    unfold atStage
    split
    · exact ha
    · split
      · exact evens _
      · exact hb
  have equals (i : ℕ) (hi : i≤r+1) : atStage a b values i=a := by
    induction i with
    | zero => simp
    | succ i ih =>
      have near := close i (by omega)
      exact (same_even _ _ (parity i) (parity (i+1)) near).symm.trans (ih (by omega))
  simpa using (equals (r+1) le_rfl).symm

theorem connect_path {r : ℕ} (mismatch : Fin r→Bool) (a b : ℤ)
    (aMode : a=0 ∨ a=2) (bMode : b=0 ∨ b=2)
    (allow : a=b ∨ ∃ i, mismatch i=true) :
    ∃ values : Fin r→ℤ, (∀ i, 0≤values i ∧ values i≤2 ∧
      values i % 2=(if mismatch i then 1 else 0)) ∧
      ∀ k≤r, Neighbor (atStage a b values k) (atStage a b values (k+1)) := by
  classical
  let mid := atStage false false mismatch
  have zeroMid : mid 0=false := at_start _ _ _
  have endMid : mid (r+1)=false := at_end _ _ _
  have relayMid (i : Fin r) : mid (i.val+1)=mismatch i := at_relay _ _ _ _
  have pivot : ∃ p : ℕ, 0<p ∧ p≤r+1 ∧ (a=b ∨ mid p=true) := by
    rcases allow with yes|⟨i,yes⟩
    · exact ⟨1,by omega,by omega,Or.inl yes⟩
    · exact ⟨i.val+1,by omega,by have h:=i.isLt; omega,Or.inr ((relayMid i).trans yes)⟩
  obtain ⟨p,pr,pl,splitOK⟩ := pivot
  let seq (k : ℕ) : ℤ := if mid k then 1 else if k<p then a else b
  let values (i : Fin r) := seq (i.val+1)
  have ends₀ : seq 0=a := by simp [seq,zeroMid,pr]
  have ends₁ : seq (r+1)=b := by simp [seq,endMid,show ¬r+1<p by omega]
  have same (k : ℕ) (hk : k≤r+1) : atStage a b values k=seq k := by
    by_cases e0 : k=0
    · subst k
      exact (at_start _ _ _).trans ends₀.symm
    by_cases er : k=r+1
    · subst k
      exact (at_end _ _ _).trans ends₁.symm
    let i : Fin r := ⟨k-1,by omega⟩
    have val : i.val+1=k := by dsimp [i]; omega
    rw [← val,at_relay]
  refine ⟨values,?_ ,?_⟩
  · intro i
    change 0 ≤ seq (i.val+1) ∧ seq (i.val+1) ≤ 2 ∧ seq (i.val+1) % 2=(if mismatch i then 1 else 0)
    by_cases m : mismatch i=true
    · simp [seq,relayMid,m]
    · have f : mismatch i=false := Bool.eq_false_iff.mpr m
      by_cases iP : i.val+1<p
      · simp only [seq,relayMid,f,Bool.false_eq_true,ite_false,ite_eq_left iP]
        rcases aMode with rfl|rfl <;> decide
      · simp only [seq,relayMid,f,Bool.false_eq_true,ite_false,ite_eq_right iP]
        rcases bMode with rfl|rfl <;> decide
  · intro k hk
    rw [same k (by omega),same (k+1) (by omega)]
    rw [neighbor_iff]
    cases hm : mid k <;> cases hn : mid (k+1)
    · by_cases l : k<p <;> by_cases s : k+1<p
      · simp [seq,hm,hn,l,s]
      · have eq : a=b := by
          have ep : k+1=p := by omega
          rcases splitOK with e|bad
          · exact e
          · rw [ep,bad] at hn
            contradiction
        simp [seq,hm,hn,eq]
      · omega
      · simp [seq,hm,hn,l,s]
    · by_cases le : k<p <;> rcases aMode with ea|ea <;> rcases bMode with eb|eb <;>
        simp [seq,hm,hn,le,ea,eb]
    · by_cases le : k+1<p <;> rcases aMode with ea|ea <;> rcases bMode with eb|eb <;>
        simp [seq,hm,hn,le,ea,eb]
    · simp [seq,hm,hn]

end PEqualNP.Outside.L_lib_2931.Reference.Upper
namespace PEqualNP.Outside.L_lib_2931.Reference.Upper

theorem selected_reference_odd (value : Bool → ℤ)
    (step : (value true-value false).natAbs=1) :
    value (!decide (value false % 2=1)) % 2=1 := by
  by_cases h : value false % 2=1
  · simp only [h,decide_true,Bool.not_true]
  · simp only [h,decide_false,Bool.not_false]
    omega
theorem stage_map {α β : Type} {r : ℕ} (f : α→β) (a b : α) (relay : Fin r→α) (k : ℕ) :
    f (atStage a b relay k)=atStage (f a) (f b) (fun j => f (relay j)) k := by
  unfold atStage
  split
  · simp_all
  · split <;> rfl

end PEqualNP.Outside.L_lib_2931.Reference.Upper

namespace PEqualNP.Outside.L_lib_2931.Helpers

abbrev Word (n d : Nat) := Fin n → Fin d

def Nice {n d} (F : Finset (Word n d)) : Prop :=
  ∀ i, (∀ u ∈ F, ∀ v ∈ F, u i = v i) ∨ (∀ u ∈ F, ∀ v ∈ F, u i = v i → u = v)

def Covers {n d} (A : Finset (Word n d)) (r : Nat) : Prop :=
  ∃ bank : Fin (2^r) → Finset (Word n d),
    (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧ ∀ j, Nice (bank j)

theorem size_of_nice {n d} (hd : 2 ≤ d) (F : Finset (Word n d)) (ok : Nice F) :
    F.card ≤ d := by
  classical
  by_cases small : F.card ≤ 1
  · omega
  obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
  have diff : ∃ i, u i ≠ v i := by
    by_contra! h
    exact hne (funext h)
  obtain ⟨i,hi⟩ := diff
  rcases ok i with same | inj
  · exact (hi (same u hu v hv)).elim
  · simpa using Finset.card_le_card_of_injOn (s := F) (t := (Finset.univ : Finset (Fin d)))
      (fun w => w i) (fun _ _ => Finset.mem_univ _) (fun u hu v hv e => inj u hu v hv e)

theorem cover_lower {n d r} (hd : 2 ≤ d) (h : Covers (Finset.univ : Finset (Word n d)) r) :
    d^(n-1) ≤ 2^r := by
  classical
  obtain ⟨bank, full, nice⟩ := h
  have all : Finset.univ.biUnion bank = Finset.univ := by
    ext w
    simpa using (full w).symm
  have count : d^n ≤ (2^r)*d := by
    calc
      d^n = (Finset.univ.biUnion bank).card := by rw [all]; simp [Word]
      _ ≤ ∑ j, (bank j).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin (2^r), d := Finset.sum_le_sum fun j _ => size_of_nice hd _ (nice j)
      _ = _ := by simp
  cases n with
  | zero => simpa using (Nat.one_le_two_pow (n := r))
  | succ n =>
    simp only [Nat.add_sub_cancel, pow_succ] at *
    exact Nat.le_of_mul_le_mul_right count (by omega)

def signature {n d} [NeZero d] (w : Word (n+1) d) : Word n d := fun i => w i.succ - w 0

theorem sig_injective_at {n d} [NeZero d] {u v : Word (n+1) d}
    (same : signature u = signature v) (i : Fin (n+1)) (eq : u i = v i) : u = v := by
  have diff (j : Fin n) : u j.succ-u 0 = v j.succ-v 0 := congrFun same j
  have at0 : u 0 = v 0 := by
    refine Fin.cases ?_ (fun j => ?_) i eq
    · exact id
    · intro h
      have e := diff j
      rw [h] at e
      exact sub_right_injective e
  apply funext
  refine Fin.cases at0 (fun j => ?_)
  have e := diff j
  rw [at0] at e
  exact sub_left_injective e

theorem cover_upper {n d r} (hd : 2 ≤ d) (bound : d^(n-1) ≤ 2^r) :
    Covers (Finset.univ : Finset (Word n d)) r := by
  classical
  letI : NeZero d := ⟨by omega⟩
  cases n with
  | zero =>
    refine ⟨fun _ => Finset.univ, ?_, ?_⟩
    · intro w
      simp
    · intro j i
      exact Fin.elim0 i
  | succ n =>
    have hcard : Fintype.card (Word n d) ≤ 2^r := by simpa [Word] using bound
    let e : Word n d ↪ Fin (2^r) := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
    let bank (j : Fin (2^r)) := Finset.univ.filter (fun w : Word (n+1) d => e (signature w) = j)
    refine ⟨bank, ?_, ?_⟩
    · intro w
      simp [bank]
    · intro j i
      right
      intro u hu v hv eq
      exact sig_injective_at (e.injective ((Finset.mem_filter.mp hu).2.trans
        (Finset.mem_filter.mp hv).2.symm)) i eq

theorem exact_cover {n d r} (hd : 2 ≤ d) :
    Covers (Finset.univ : Finset (Word n d)) r ↔ d^(n-1) ≤ 2^r :=
  ⟨cover_lower hd, cover_upper hd⟩

end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers
open scoped Classical

def wordSet {n d} (w : Word n d) : Finset (Fin n × Fin d) :=
  Finset.univ.filter (fun x => w x.1 = x.2)

def Target {n d} (A : Finset (Word n d)) (S : Finset (Fin n × Fin d)) :=
  ∃ w ∈ A, ∀ x ∈ S, w x.1 = x.2

theorem at_word {n d} (w : Word n d) (i : Fin n) : (i, w i) ∈ wordSet w := by
  simp [wordSet]

theorem target_word {n d} {A : Finset (Word n d)} {w : Word n d} :
    Target A (wordSet w) ↔ w ∈ A := by
  constructor
  · rintro ⟨v,hv,h⟩
    have e : v = w := funext fun i => h (i,w i) (at_word w i)
    simpa [e] using hv
  · exact fun h => ⟨w,h, fun x hx => (Finset.mem_filter.mp hx).2⟩

theorem incompatible {n d} (A : Finset (Word n d)) {u v : Word n d} (hne : u ≠ v) :
    ¬ Target A (wordSet u ∪ wordSet v) := by
  rintro ⟨w,_,h⟩
  apply hne
  funext i
  exact (h _ (Finset.mem_union_left _ (at_word u i))).symm.trans
    (h _ (Finset.mem_union_right _ (at_word v i)))

theorem necessity {n d r : Nat} (A : Finset (Word n d))
    (Feas : Fin (2^r) → Finset (Fin n × Fin d) → Nat → Prop)
    (character : ∀ S, Target A S ↔ ∃ c t, Feas c S t ∧ t ≤ 1)
    (uncross : ∀ {c S T a b}, Feas c S a → Feas c T b →
      ∃ x y, Feas c (S ∩ T) x ∧ Feas c (S ∪ T) y ∧ x+y ≤ a+b) : Covers A r := by
  classical
  let bank := fun c => (Finset.univ : Finset (Word n d)).filter
    (fun w => ∃ t, Feas c (wordSet w) t ∧ t ≤ 1)
  have member (c) (w) : w ∈ bank c ↔ ∃ t, Feas c (wordSet w) t ∧ t ≤ 1 := by simp [bank]
  refine ⟨bank, ?_, ?_⟩
  · intro w
    rw [← target_word, character]
    exact exists_congr fun c => (member c w).symm
  · intro c i
    by_cases inj : ∀ u ∈ bank c, ∀ v ∈ bank c, u i = v i → u = v
    · exact Or.inr inj
    · left
      push Not at inj
      obtain ⟨u,hu,v,hv,euv,ne⟩ := inj
      obtain ⟨a,hua,ha⟩ := (member c u).mp hu
      obtain ⟨b,hvb,hb⟩ := (member c v).mp hv
      obtain ⟨x,y,meet,join,hcost⟩ := uncross hua hvb
      have high : ¬ y ≤ 1 := fun h => incompatible A ne
        ((character _).mpr ⟨c,y,join,h⟩)
      have free : x = 0 := by omega
      have singleton : (i,u i) ∈ wordSet u ∩ wordSet v := by
        exact Finset.mem_inter.mpr ⟨at_word u i, euv ▸ at_word v i⟩
      have forced (w : Word n d) (hw : w ∈ bank c) : u i = w i := by
        obtain ⟨t,ht,hle⟩ := (member c w).mp hw
        obtain ⟨q,p,_,combined,sum⟩ := uncross meet ht
        obtain ⟨z,_,hz⟩ := (character _).mpr ⟨c,p,combined,by omega⟩
        exact (hz _ (Finset.mem_union_left _ singleton)).symm.trans
          (hz _ (Finset.mem_union_right _ (at_word w i)))
      exact fun w hw z hz => (forced w hw).symm.trans (forced z hz)

end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers
open scoped Classical
abbrev Symbol (n d : Nat) := Fin n × Fin d

def Seen {n d} (F : Finset (Word n d)) (v : Symbol n d) := ∃ u ∈ F, u v.1 = v.2
def Required {n d} (F : Finset (Word n d)) (tag : Word n d → Fin d)
    (v : Symbol n d) (t : Fin d) :=
  (∃ u ∈ F, u v.1 = v.2 ∧ tag u = t) ∧ ¬ ∀ u ∈ F, u v.1 = v.2

theorem decode_bank {n d} (F : Finset (Word n d)) (tag : Word n d → Fin d)
    (inj : Set.InjOn tag (F : Set (Word n d))) (S : Finset (Symbol n d))
    (existsWord : F.Nonempty) (seen : ∀ v ∈ S, Seen F v) (active : Finset (Fin d))
    (budget : active.card ≤ 1) (requires : ∀ v ∈ S, ∀ t, Required F tag v t → t ∈ active) :
    Target F S := by
  classical
  by_cases constant : ∀ v ∈ S, ∀ u ∈ F, u v.1 = v.2
  · obtain ⟨u,hu⟩ := existsWord
    exact ⟨u,hu,fun v hv => constant v hv u hu⟩
  · push Not at constant
    obtain ⟨x,hx,v,hv,diff⟩ := constant
    obtain ⟨u,hu,hux⟩ := seen x hx
    have tu := requires x hx (tag u) ⟨⟨u,hu,hux,rfl⟩,fun h => diff (h v hv)⟩
    refine ⟨u,hu,?_⟩
    intro y hy
    by_contra wrong
    obtain ⟨z,hz,hzy⟩ := seen y hy
    have tz := requires y hy (tag z) ⟨⟨z,hz,hzy,rfl⟩,fun h => wrong (h u hu)⟩
    have te := Finset.card_le_one.mp budget _ tu _ tz
    exact wrong ((inj hu hz te) ▸ hzy)

theorem encode_bank {n d} (F : Finset (Word n d)) (nice : Nice F) (tag : Word n d → Fin d)
    {S : Finset (Symbol n d)} {w : Word n d} (hw : w ∈ F)
    (agrees : ∀ v ∈ S, w v.1 = v.2) :
    ∀ v ∈ S, ∀ t, Required F tag v t → t = tag w := by
  intro v hv t req
  obtain ⟨⟨u,hu,eq,ht⟩,nonconstant⟩ := req
  rcases nice v.1 with con|sep
  · exact (nonconstant (fun z hz => (con z hz u hu).trans eq)).elim
  · exact ht.symm.trans (congrArg tag (sep u hu w hw (eq.trans (agrees v hv).symm)))

noncomputable def label {n d} (hd : 2 ≤ d) (F : Finset (Word n d)) (nice : Nice F) :
    Word n d → Fin d := fun w =>
  if h : w ∈ F then
    Fin.castLE (by simpa using size_of_nice hd F nice) ((Fintype.equivFin F) ⟨w,h⟩)
  else ⟨0,by omega⟩

theorem label_inj {n d} (hd : 2 ≤ d) (F : Finset (Word n d)) (nice : Nice F) :
    Set.InjOn (label hd F nice) (F : Set (Word n d)) := by
  intro x hx y hy e
  change x ∈ F at hx
  change y ∈ F at hy
  simp only [label,dif_pos hx,dif_pos hy] at e
  exact congrArg Subtype.val ((Fintype.equivFin F).injective (Fin.ext (congrArg (fun z : Fin d => z.val) e)))

end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers
open scoped Classical
open PEqualNP.Outside.L_lib_2931.Reference

structure Net (V X E : Type) where
  s : X
  port : V → X
  a : E → X
  b : E → X
  kind : E → Fin 4

def Link {V X E : Type} (G : Net V X E) (u v : X) :=
  ∃ e, G.kind e ≠ 0 ∧ ((G.a e = u ∧ G.b e = v) ∨ (G.a e = v ∧ G.b e = u))

def Host {V X E : Type} (G : Net V X E) (r : Nat) :=
  Function.Injective G.port ∧ (∀ i, G.port i ≠ G.s) ∧
  ∃ g : X → Fin (r+1), g G.s = 0 ∧ (∀ i, g (G.port i) = 0) ∧
    ∀ u v, Relation.ReflTransGen (Link G) u v ↔ g u = g v

structure Fit {V X E : Type} [DecidableEq V] (G : Net V X E) (S : Finset V) (h : X → Int) : Prop where
  anchor : h G.s = 0
  ports : ∀ v, h (G.port v) = (if v ∈ S then 2 else 0)
  bound : ∀ i, -(2:Int) ≤ h i ∧ h i ≤ 2
  walls : ∀ e, WallOK (G.kind e) (h (G.b e)-h (G.a e))

def Cost {V X E : Type} [Fintype E] (G : Net V X E) (toll : E → Int → Nat) (h : X → Int) :=
  ∑ e, toll e (h (G.b e)-h (G.a e))

def Models {V X E : Type} [Fintype E] [DecidableEq V]
    (G : Net V X E) (toll : E → Int → Nat) (S : Finset V) :=
  ∃ (h : X → Int) (f : X → Nat → Fin 3) (mid : E → Fin 3),
    h G.s = 0 ∧ (∀ v, h (G.port v) = (if v ∈ S then 2 else 0)) ∧
    (∀ i, Winding (f i) (h i)) ∧
    (∀ e, mid e ≠ f (G.a e) 12 ∧ mid e ≠ f (G.b e) 12 ∧
      WallOK (G.kind e) (h (G.b e)-h (G.a e))) ∧ Cost G toll h ≤ 1

theorem fits_iff {V X E : Type} [Fintype E] [DecidableEq V]
    (G : Net V X E) (toll : E → Int → Nat) (S : Finset V) :
    Models G toll S ↔ ∃ h, Fit G S h ∧ Cost G toll h ≤ 1 := by
  constructor
  · rintro ⟨h,f,mid,anchor,ports,cycles,edges,budget⟩
    exact ⟨h,⟨anchor,ports,fun u => (winding_iff (h u)).mp ⟨f u,cycles u⟩,
      fun e => (edges e).2.2⟩,budget⟩
  · rintro ⟨h,fit,budget⟩
    choose f hf using fun u => (winding_iff (h u)).mpr (fit.bound u)
    refine ⟨h,f,fun _ => 1,fit.anchor,fit.ports,hf,?_,budget⟩
    intro e
    have a := (hf (G.a e)).2.1
    have b := (hf (G.b e)).2.1
    exact ⟨by simpa [a],by simpa [b], fit.walls e⟩

end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers
open scoped Classical
open PEqualNP.Outside.L_lib_2931.Reference

theorem network_lower {n d r N q : Nat}
    (G : Net (Fin n × Fin d) (Fin N) (Fin q)) (host : Host G r)
    (toll : Fin q → Int → Nat) (A : Finset (Word n d))
    (rep : ∀ S, Models G toll S ↔ PEqualNP.Outside.L_lib_2931.Helpers.Target A S) : Covers A r := by
  classical
  obtain ⟨inj,off,group,gs,gp,gc⟩ := host
  let e : Fin n × Fin d ≃ Fin (n*d) := finProdFinEquiv
  let H : Network (n*d) r N q := ⟨G.s,G.port ∘ e.symm,G.a,G.b,G.kind,group,
    inj.comp e.symm.injective,fun i => off _,gs,fun i => gp _,gc⟩
  let idx (S : Finset (Fin n × Fin d)) := S.map e.toEmbedding
  have fit_eq (S h) : Fit G S h ↔ H.Fit (idx S) h := by
    constructor
    · intro f
      refine ⟨f.anchor,?_,f.bound,f.walls⟩
      intro j
      change h (G.port (e.symm j)) = _
      rw [f.ports]
      simp [idx]
    · intro f
      refine ⟨f.anchor,?_,f.range,f.walls⟩
      intro v
      simpa [H,idx] using f.ports (e v)
  let code : (Fin r → Bool) ≃ Fin (2^r) := (Fintype.equivFin _).trans (finCongr (by simp))
  let F := fun (c : Fin (2^r)) (S : Finset (Fin n × Fin d)) (t : Nat) =>
    ∃ h, H.Fit (idx S) h ∧ code (H.mode h) = c ∧ H.cost toll h = t
  apply necessity A F
  · intro S
    rw [← rep, fits_iff]
    constructor
    · rintro ⟨h,fit,le⟩
      exact ⟨_,_,⟨h,(fit_eq S h).mp fit,rfl,rfl⟩,le⟩
    · rintro ⟨_,_,⟨h,fit,_,rfl⟩,le⟩
      exact ⟨h,(fit_eq S h).mpr fit,le⟩
  · rintro c S T a b ⟨h,fh,eh,rfl⟩ ⟨k,fk,ek,rfl⟩
    have same := code.injective (eh.trans ek.symm)
    have even := H.sameParity_of_mode fh fk same
    obtain ⟨m,j⟩ := H.meet_join_fit fh fk even
    have modeEq (op : Int → Int → Int) (choice : ∀ a b, op a b = a ∨ op a b = b) :
        H.mode (fun x => op (h x) (k x)) = H.mode h := by
      funext i
      rcases choice (h (H.representative i)) (k (H.representative i)) with a|b
      · simp [Network.mode,a]
      · simpa [Network.mode,b] using (congrFun same i).symm
    refine ⟨_,_,⟨_,?_,(congrArg code (modeEq min min_choice)).trans eh,rfl⟩,
      ⟨_,?_,(congrArg code (modeEq max max_choice)).trans eh,rfl⟩,(H.meet_join_cost fh fk even toll).le⟩
    · simp only [idx,Finset.map_inter]
      convert m using 1 <;> congr! 8
    · simp only [idx,Finset.map_union]
      convert j using 1 <;> congr! 8

end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers
namespace Layout
open PEqualNP.Outside.L_lib_2931.Reference
abbrev V (n d : Nat) := Fin n × Fin d
abbrev Token (n d : Nat) := Option (V n d)
abbrev Code (r : Nat) := Fin r → Bool

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1600000 in
inductive Node (n d r : Nat) where
  | zero | one | pin (x : Token n d)
  | ref (j : Fin r) (b : Bool)
  | relay (c : Code r) (x : Token n d) (j : Fin r)
  | shadow (c : Code r) (x : Token n d)
  | row (c : Code r) (t : Fin d)
  | guard (c : Code r) (v : V n d) (t : Fin d)
  | down (c : Code r) (v : V n d) (t : Fin d)
  deriving DecidableEq, Fintype

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1600000 in
inductive Edge (n d r : Nat) where
  | anchor | high | pinRange (x : Token n d)
  | refPair (j : Fin r) | refRange (j : Fin r) (b : Bool)
  | relayLink (c : Code r) (x : Token n d) (j : Fin r)
  | scan (c : Code r) (x : Token n d) (t : Fin (r+1))
  | shadowRange (c : Code r) (x : Token n d)
  | rowRange (c : Code r) (t : Fin d)
  | guardRange (c : Code r) (v : V n d) (t : Fin d)
  | shift (c : Code r) (v : V n d) (t : Fin d)
  | capX (c : Code r) (v : V n d) (t : Fin d)
  | capRow (c : Code r) (v : V n d) (t : Fin d)
  deriving DecidableEq, Fintype

variable {n d r : Nat}

def stage (c : Code r) (x : Token n d) (t : Nat) : Node n d r :=
  Upper.atStage (.pin x) (.shadow c x) (fun j => .relay c x j) t

def tail : Edge n d r → Node n d r
  | .anchor => .zero
  | .high | .pinRange _ | .refRange _ _ | .shadowRange _ _ | .rowRange _ _ | .guardRange _ _ _ => .one
  | .refPair j => .ref j false
  | .relayLink c _ j => .ref j (!(c j))
  | .scan c x t => stage c x t.val
  | .shift c v t | .capX c v t | .capRow c v t => .down c v t

def head : Edge n d r → Node n d r
  | .anchor => .one
  | .high => .pin none
  | .pinRange x => .pin x
  | .refRange j b => .ref j b
  | .refPair j => .ref j true
  | .relayLink c x j => .relay c x j
  | .scan c x t => stage c x (t.val+1)
  | .shadowRange c x => .shadow c x
  | .rowRange c t | .capRow c _ t => .row c t
  | .guardRange c v t | .shift c v t => .guard c v t
  | .capX c v _ => .shadow c (some v)

def kind : Edge n d r → Fin 4
  | .anchor | .high | .shift .. => 2
  | .pinRange .. | .refPair .. | .relayLink .. | .shadowRange .. | .rowRange .. | .guardRange .. => 1
  | _ => 0

def net (n d r : Nat) : Net (V n d) (Node n d r) (Edge n d r) :=
  ⟨.zero,fun v => .pin (some v),tail,head,kind⟩

def group : Node n d r → Fin (r+1)
  | .ref j _ | .relay _ _ j => j.succ
  | _ => 0

def representative : Fin (r+1) → Node n d r := Fin.cases .zero (fun j => .ref j false)

theorem edge_agrees (e : Edge n d r) (hk : kind e ≠ 0) : group (tail e) = group (head e) := by
  cases e <;> simp [head,tail,group,kind] at hk ⊢

abbrev Reach (u v : Node n d r) := Relation.ReflTransGen (Link (net n d r)) u v

theorem back (e : Edge n d r) (h : kind e ≠ 0) : Reach (head e) (tail e) := by
  exact .single ⟨e,h,Or.inr ⟨rfl,rfl⟩⟩

theorem forth (e : Edge n d r) (h : kind e ≠ 0) : Reach (tail e) (head e) := by
  exact .single ⟨e,h,Or.inl ⟨rfl,rfl⟩⟩

theorem ref_rep (j : Fin r) (b : Bool) : Reach (.ref j b : Node n d r) (.ref j false) := by
  cases b
  · exact .refl
  · exact back (.refPair j) (by simp [kind])

theorem to_rep (x : Node n d r) : Reach x (representative (group x)) := by
  have h1 : Reach (.one : Node n d r) .zero := back .anchor (by simp [kind])
  cases x with
  | zero => exact .refl
  | one => exact h1
  | pin x => exact (back (.pinRange x) (by simp [kind])).trans h1
  | ref j b => exact ref_rep j b
  | relay c x j => exact (back (.relayLink c x j) (by simp [kind])).trans (ref_rep j _)
  | shadow c x => exact (back (.shadowRange c x) (by simp [kind])).trans h1
  | row c t => exact (back (.rowRange c t) (by simp [kind])).trans h1
  | guard c v t => exact (back (.guardRange c v t) (by simp [kind])).trans h1
  | down c v t =>
    exact (forth (.shift c v t) (by simp [kind])).trans ((back (.guardRange c v t) (by simp [kind])).trans h1)

theorem reverse {x y : Node n d r} (h : Reach x y) : Reach y x := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨i,hi,dir⟩ := e
    exact ih.head ⟨i,hi,dir.symm⟩

theorem is_host : Host (net n d r) r := by
  refine ⟨?_, ?_, group, rfl, fun _ => rfl, ?_⟩
  · intro a b h
    simpa [net] using h
  · intro i h
    cases h
  intro x y
  constructor
  · intro p
    induction p with
    | refl => rfl
    | tail _ edge ih =>
      rcases edge with ⟨e,he,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · exact ih.trans (edge_agrees e he)
      · exact ih.trans (edge_agrees e he).symm
  · intro h
    have hx := to_rep x
    rw [h] at hx
    exact hx.trans (reverse (to_rep y))

def limit (n d r : Nat) := 64*(n+1)*(d+1)*(r+d+2)*(2^r+1)

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1600000 in
theorem node_bound : Fintype.card (Node n d r) ≤ limit n d r := by
  rw [← Fintype.card_congr (Node.proxyTypeEquiv n d r)]
  simp [Node.proxyType, V,Token,Code,limit,Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
  <;> ring_nf <;> omega

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1600000 in
theorem edge_bound : Fintype.card (Edge n d r) ≤ limit n d r := by
  rw [← Fintype.card_congr (Edge.proxyTypeEquiv n d r)]
  simp [Edge.proxyType, V,Token,Code,limit,Fintype.card_option,Fintype.card_sum,Fintype.card_prod]
  <;> ring_nf <;> omega

end Layout
end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers.Layout
open scoped Classical
open PEqualNP.Outside.L_lib_2931.Reference
open PEqualNP.Outside.L_lib_2931.Reference.Upper
variable {n d r : Nat}

def bit (b : Bool) : Int := if b then 2 else 0
def pinVal (S : Finset (V n d)) : Token n d → Int
  | none => 2
  | some v => if v ∈ S then 2 else 0

theorem pin_cases (S : Finset (V n d)) (x : Token n d) : pinVal S x = 0 ∨ pinVal S x = 2 := by
  cases x with
  | none => exact Or.inr rfl
  | some v => by_cases h : v ∈ S <;> simp [pinVal,h]

theorem bit_cases (b : Bool) : bit b = 0 ∨ bit b = 2 := by cases b <;> simp [bit]

def sh (mode c : Code r) (S : Finset (V n d)) (x : Token n d) : Int :=
  if c = mode then pinVal S x else 0

theorem sh_cases (mode c : Code r) (S : Finset (V n d)) (x : Token n d) :
    sh mode c S x = 0 ∨ sh mode c S x = 2 := by
  by_cases e : c = mode <;> simp [sh,e,pin_cases]

def reference (mode : Code r) (j : Fin r) (b : Bool) : Int := if b=mode j then 0 else 1
def mismatch (mode c : Code r) (j : Fin r) : Bool := mode j != c j

theorem mismatch_some {mode c : Code r} (hne : c ≠ mode) : ∃ j, mismatch mode c j = true := by
  by_contra! h
  apply hne
  funext i
  have := h i
  cases hm : mode i <;> cases hc : c i <;> simp_all [mismatch]

theorem realize (mode : Code r) (S : Finset (V n d)) (flags : Code r → Fin d → Bool) :
    ∃ h, Fit (net n d r) S h ∧ h .one = 1 ∧
      (∀ c x, h (.shadow c x) = sh mode c S x) ∧
      (∀ c t, h (.row c t) = bit (flags c t)) ∧
      (∀ c v t, h (.down c v t) = max (sh mode c S (some v)) (bit (flags c t)) - 1) := by
  classical
  have paths (c : Code r) (x : Token n d) := connect_path (mismatch := mismatch mode c)
    (pinVal S x) (sh mode c S x) (pin_cases S x) (sh_cases mode c S x) (by
      by_cases e : c=mode
      · exact Or.inl (by simp [sh,e])
      · exact Or.inr (mismatch_some e))
  choose relay spec using paths
  let guard := fun (c : Code r) (v : V n d) (t : Fin d) => max (sh mode c S (some v)) (bit (flags c t))
  let h : Node n d r → Int
    | .zero => 0
    | .one => 1
    | .pin x => pinVal S x
    | .ref j b => reference mode j b
    | .relay c x j => relay c x j
    | .shadow c x => sh mode c S x
    | .row c t => bit (flags c t)
    | .guard c v t => guard c v t
    | .down c v t => guard c v t-1
  have gcase (c v t) : guard c v t = 0 ∨ guard c v t = 2 := by
    dsimp [guard]
    rcases sh_cases mode c S (some v) with a|a <;>
      rcases bit_cases (flags c t) with b|b <;> simp [a,b]
  have bounds (x) : -(2:Int) ≤ h x ∧ h x ≤ 2 := by
    cases x with
    | zero => norm_num [h]
    | one => norm_num [h]
    | pin x => dsimp [h]; have := pin_cases S x; omega
    | ref j b => dsimp [h,reference]; split <;> decide
    | relay c x j => dsimp [h]; have := (spec c x).1 j; omega
    | shadow c x => dsimp [h]; have := sh_cases mode c S x; omega
    | row c t => dsimp [h]; have := bit_cases (flags c t); omega
    | guard c v t => dsimp [h]; have := gcase c v t; omega
    | down c v t => change -(2:Int) ≤ guard c v t-1 ∧ guard c v t-1 ≤ 2; have := gcase c v t; omega
  have stageH c x k : h (stage c x k) = atStage (pinVal S x) (sh mode c S x) (relay c x) k :=
    stage_map h _ _ _ k
  have walls (e : Edge n d r) : WallOK (kind e) (h (head e)-h (tail e)) := by
    cases e with
    | anchor => rfl
    | high => rfl
    | pinRange x =>
      change (pinVal S x-1).natAbs = 1
      rcases pin_cases S x with a|a <;> rw [a] <;> decide
    | refPair j =>
      change (reference mode j true - reference mode j false).natAbs = 1
      cases e : mode j <;> simp [reference,e]
    | refRange j b =>
      change (reference mode j b-1).natAbs ≤ 1
      simp only [reference]; split <;> decide
    | relayLink c x j =>
      change (relay c x j-reference mode j (!(c j))).natAbs = 1
      obtain ⟨lo,hi,par⟩ := (spec c x).1 j
      cases a : mode j <;> cases b : c j <;> simp [mismatch,reference,a,b] at par ⊢ <;> omega
    | scan c x t =>
      change Neighbor (h (stage c x t.val)) (h (stage c x (t.val+1)))
      rw [stageH,stageH]
      exact (spec c x).2 t.val (by have := t.isLt; omega)
    | shadowRange c x =>
      change (sh mode c S x-1).natAbs = 1
      rcases sh_cases mode c S x with a|a <;> rw [a] <;> decide
    | rowRange c t =>
      change (bit (flags c t)-1).natAbs = 1
      rcases bit_cases (flags c t) with a|a <;> rw [a] <;> decide
    | guardRange c v t =>
      change (guard c v t-1).natAbs = 1
      rcases gcase c v t with a|a <;> rw [a] <;> decide
    | shift c v t => change guard c v t-(guard c v t-1)=1; omega
    | capX c v t =>
      change (sh mode c S (some v)-(max (sh mode c S (some v)) (bit (flags c t))-1)).natAbs ≤ 1
      rcases sh_cases mode c S (some v) with a|a <;> rcases bit_cases (flags c t) with b|b <;> rw [a,b] <;> decide
    | capRow c v t =>
      change (bit (flags c t)-(max (sh mode c S (some v)) (bit (flags c t))-1)).natAbs ≤ 1
      rcases sh_cases mode c S (some v) with a|a <;> rcases bit_cases (flags c t) with b|b <;> rw [a,b] <;> decide
  exact ⟨h,⟨rfl,fun _ => rfl,bounds,walls⟩,rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

end PEqualNP.Outside.L_lib_2931.Helpers.Layout

namespace PEqualNP.Outside.L_lib_2931.Helpers.Layout
open PEqualNP.Outside.L_lib_2931.Reference PEqualNP.Outside.L_lib_2931.Reference.Upper
variable {n d r : Nat}

def activeMode (h : Node n d r → Int) (j : Fin r) := decide (h (.ref j false) % 2 = 1)

theorem one_value {S} {h : Node n d r → Int} (fit : Fit (net n d r) S h) : h .one = 1 := by
  have e := fit.walls .anchor
  change h .one - h .zero = 1 at e
  have z : h .zero = 0 := fit.anchor
  omega

theorem pin_value {S} {h : Node n d r → Int} (fit : Fit (net n d r) S h) (x : Token n d) :
    h (.pin x) = pinVal S x := by
  cases x with
  | none =>
    have e := fit.walls .high
    change h (.pin none) - h .one = 1 at e
    have one := one_value fit
    change h (.pin none) = 2
    omega
  | some v => exact fit.ports v

theorem read_active {S} {h : Node n d r → Int} (fit : Fit (net n d r) S h) (x : Token n d) :
    h (.shadow (activeMode h) x) = pinVal S x := by
  let c := activeMode h
  have pin : h (.pin x) % 2 = 0 := by
    rw [pin_value fit]
    rcases pin_cases S x with e|e <;> simp [e]
  have shEven : h (.shadow c x) % 2 = 0 := by
    have e := fit.walls (.shadowRange c x)
    change (h (.shadow c x) - h .one).natAbs = 1 at e
    have one := one_value fit
    omega
  have relayEven (j : Fin r) : h (.relay c x j) % 2 = 0 := by
    have pair := fit.walls (.refPair j)
    change (h (.ref j true)-h (.ref j false)).natAbs = 1 at pair
    have odd : h (.ref j (!(c j))) % 2 = 1 := selected_reference_odd (fun b => h (.ref j b)) pair
    have e := fit.walls (.relayLink c x j)
    change (h (.relay c x j)-h (.ref j (!(c j)))).natAbs = 1 at e
    omega
  have steps (k : Nat) (hk : k ≤ r) :
      Neighbor (atStage (h (.pin x)) (h (.shadow c x)) (fun j => h (.relay c x j)) k)
        (atStage (h (.pin x)) (h (.shadow c x)) (fun j => h (.relay c x j)) (k+1)) := by
    have e := fit.walls (.scan c x ⟨k,by omega⟩)
    change Neighbor (h (stage c x k)) (h (stage c x (k+1))) at e
    simpa only [stage,stage_map] using e
  exact (even_path _ _ _ pin shEven relayEven steps).symm.trans (pin_value fit x)

theorem row_bit {S} {h : Node n d r → Int} (fit : Fit (net n d r) S h) (c : Code r) (t : Fin d) :
    h (.row c t) = 0 ∨ h (.row c t) = 2 := by
  have a := fit.walls (.rowRange c t)
  change (h (.row c t)-h .one).natAbs = 1 at a
  have b := one_value fit
  omega

theorem cap_diff {S} {h : Node n d r → Int} (fit : Fit (net n d r) S h)
    (c : Code r) (v : V n d) (t : Fin d) (x : h (.shadow c (some v)) = 2)
    (off : h (.row c t) = 0) : h (.row c t)-h (.down c v t) = -1 := by
  have a := fit.walls (.capX c v t)
  change (h (.shadow c (some v))-h (.down c v t)).natAbs ≤ 1 at a
  have b := fit.walls (.capRow c v t)
  change (h (.row c t)-h (.down c v t)).natAbs ≤ 1 at b
  omega

end PEqualNP.Outside.L_lib_2931.Helpers.Layout

namespace PEqualNP.Outside.L_lib_2931.Helpers.Layout
open scoped Classical
variable {n d r : Nat}

def forbidden (bank : Code r → Finset (Word n d)) (c : Code r) : Token n d → Prop
  | none => ¬ (bank c).Nonempty
  | some v => ¬ Seen (bank c) v

noncomputable def fee (bank : Code r → Finset (Word n d)) (tag : Code r → Word n d → Fin d) :
    Edge n d r → Int → Nat
  | .shadowRange c x, z => if forbidden bank c x ∧ z=1 then 2 else 0
  | .rowRange _ _, z => if z=1 then 1 else 0
  | .capRow c v t, z => if Required (bank c) (tag c) v t ∧ z= -1 then 2 else 0
  | _, _ => 0

def pay (toll : Edge n d r → Int → Nat) (h : Node n d r → Int) (e : Edge n d r) :=
  toll e (h (head e)-h (tail e))

theorem price_read (bank : Code r → Finset (Word n d)) (tag : Code r → Word n d → Fin d)
    (injs : ∀ c, Set.InjOn (tag c) (bank c : Set (Word n d)))
    (S : Finset (V n d)) (h : Node n d r → Int) (fit : Fit (net n d r) S h)
    (budget : Cost (net n d r) (fee bank tag) h ≤ 1) :
    PEqualNP.Outside.L_lib_2931.Helpers.Target (bank (activeMode h)) S := by
  classical
  let c := activeMode h
  let p := pay (fee bank tag) h
  change (∑ e, p e) ≤ 1 at budget
  have one := one_value fit
  have each (e : Edge n d r) : p e ≤ 1 :=
    (Finset.single_le_sum (f := p) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans budget
  have allowed (x : Token n d) (hx : pinVal S x = 2) : ¬ forbidden bank c x := by
    intro bad
    have eq : h (.shadow c x) = 2 := (read_active fit x).trans hx
    have e := each (.shadowRange c x)
    simp [p,pay,fee,head,tail,bad,eq,one] at e
  have nonempty : (bank c).Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    simpa [forbidden] using allowed none rfl
  have seen (v) (hv : v ∈ S) : Seen (bank c) v := by
    simpa [forbidden] using allowed (some v) (by simp [pinVal,hv])
  let selected := Finset.univ.filter fun t : Fin d => h (.row c t) = 2
  have activePays {t : Fin d} (ht : t ∈ selected) : p (.rowRange c t) = 1 := by
    have eq := (Finset.mem_filter.mp ht).2
    simp [p,pay,fee,head,tail,one,eq]
  have bound : selected.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    let ex : Edge n d r := .rowRange c x
    let ey : Edge n d r := .rowRange c y
    have hne : ex ≠ ey := fun e => ne (by simpa [ex,ey] using e)
    have hsum : ∑ e ∈ ({ex,ey} : Finset (Edge n d r)), p e ≤ ∑ e, p e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    have hx' : p ex = 1 := activePays hx
    have hy' : p ey = 1 := activePays hy
    simp [hne,hx',hy'] at hsum
    omega
  apply decode_bank (bank c) (tag c) (injs c) S nonempty seen selected bound
  intro v hv t req
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  rcases row_bit fit c t with off|on
  · have emit : h (.shadow c (some v)) = 2 :=
      (read_active fit (some v)).trans (by simp [pinVal,hv])
    have dif := cap_diff fit c v t emit off
    have e := each (.capRow c v t)
    simp [p,pay,fee,head,tail,req,dif] at e
  · exact on

theorem price_write (bank : Code r → Finset (Word n d)) (nice : ∀ c, Nice (bank c))
    (tag : Code r → Word n d → Fin d) (mode : Code r) (S : Finset (V n d))
    (w : Word n d) (hw : w ∈ bank mode) (agrees : ∀ v ∈ S, w v.1 = v.2) :
    Models (net n d r) (fee bank tag) S := by
  classical
  let flags (c : Code r) (t : Fin d) := decide (c=mode ∧ t=tag mode w)
  obtain ⟨h,fit,one,shadow,row,down⟩ := realize mode S flags
  rw [fits_iff]
  refine ⟨h,fit,?_⟩
  let p := pay (fee bank tag) h
  change (∑ e, p e) ≤ 1
  let paid : Edge n d r := .rowRange mode (tag mode w)
  have allow (c : Code r) (x : Token n d) (act : sh mode c S x = 2) : ¬ forbidden bank c x := by
    by_cases ec : c=mode
    · subst c
      cases x with
      | none => exact fun no => no ⟨w,hw⟩
      | some v =>
        by_cases hv : v ∈ S
        · exact fun no => no ⟨w,hw,agrees v hv⟩
        · simp [sh,pinVal,hv] at act
    · simp [sh,ec] at act
  have unit : p paid = 1 := by simp [paid,p,pay,fee,tail,head,one,row,flags,bit]
  have rest (e : Edge n d r) (ne : e ≠ paid) : p e = 0 := by
    cases e with
    | shadowRange c x =>
      change (if forbidden bank c x ∧ h (.shadow c x)-h .one=1 then 2 else 0) = 0
      rw [shadow,one]
      split
      · rename_i hit
        exact (allow c x (by omega) hit.1).elim
      · rfl
    | rowRange c t =>
      have diff : ¬ (c=mode ∧ t=tag mode w) := by
        rintro ⟨rfl,rfl⟩
        exact ne rfl
      simp [p,pay,fee,head,tail,row,one,bit,flags,diff]
    | capRow c v t =>
      change (if Required (bank c) (tag c) v t ∧ h (.row c t)-h (.down c v t)= -1 then 2 else 0) = 0
      rw [down,row]
      split
      · rename_i bad
        have shv := sh_cases mode c S (some v)
        have bv := bit_cases (flags c t)
        have high : sh mode c S (some v) = 2 := by omega
        have low : bit (flags c t) = 0 := by omega
        by_cases eq : c=mode
        · subst c
          by_cases hv : v ∈ S
          · have tagEq := encode_bank _ (nice mode) (tag mode) hw agrees v hv t bad.1
            simp [bit,flags,tagEq] at low
          · simp [sh,pinVal,hv] at high
        · simp [sh,eq] at high
      · rfl
    | _ => rfl
  rw [Finset.sum_eq_single paid (fun e _ ne => rest e ne) (by simp),unit]

end PEqualNP.Outside.L_lib_2931.Helpers.Layout

namespace PEqualNP.Outside.L_lib_2931.Helpers
open scoped Classical

variable {V X E : Type} [Fintype X] [Fintype E] [DecidableEq V]

noncomputable def pack (G : Net V X E) : Net V (Fin (Fintype.card X)) (Fin (Fintype.card E)) :=
  let ix := Fintype.equivFin X
  let ie := Fintype.equivFin E
  ⟨ix G.s, ix ∘ G.port, ix ∘ G.a ∘ ie.symm, ix ∘ G.b ∘ ie.symm, G.kind ∘ ie.symm⟩

theorem link_pack (G : Net V X E) (x y : X) : Link (pack G) (Fintype.equivFin X x)
    (Fintype.equivFin X y) ↔ Link G x y := by
  let ie := Fintype.equivFin E
  constructor
  · rintro ⟨e,k,h⟩
    exact ⟨ie.symm e,k,by simpa [pack,ie] using h⟩
  · rintro ⟨e,k,h⟩
    refine ⟨ie e,by simpa [pack,ie] using k,by simpa [pack,ie] using h⟩

theorem pack_host {r} (G : Net V X E) (hg : Host G r) : Host (pack G) r := by
  obtain ⟨inj,off,g,z,p,comp⟩ := hg
  let ix := Fintype.equivFin X
  refine ⟨ix.injective.comp inj,fun i e => off i (ix.injective e), g ∘ ix.symm,?_,?_,?_⟩
  · simpa [pack,ix] using z
  · intro i
    simpa [pack,ix] using p i
  · intro u v
    constructor
    · intro path
      apply (comp _ _).mp
      induction path with
      | refl => exact .refl
      | tail _ e ih =>
        apply ih.tail
        apply (link_pack G _ _).mp
        simpa [ix] using e
    · intro eq
      have chain := (comp _ _).mpr eq
      have lift {x y} (p : Relation.ReflTransGen (Link G) x y) :
          Relation.ReflTransGen (Link (pack G)) (ix x) (ix y) := by
        induction p with
        | refl => exact .refl
        | tail _ e ih => exact ih.tail ((link_pack G _ _).mpr e)
      simpa [ix] using lift chain

theorem pack_models (G : Net V X E) (toll : E → Int → Nat) (S : Finset V) :
    Models (pack G) (toll ∘ (Fintype.equivFin E).symm) S ↔ Models G toll S := by
  let ix := Fintype.equivFin X
  let ie := Fintype.equivFin E
  have total (h : Fin (Fintype.card X) → Int) :
      Cost (pack G) (toll ∘ ie.symm) h = Cost G toll (h ∘ ix) := by
    unfold Cost
    rw [← Equiv.sum_comp ie]
    simp [pack,ie,ix]
  rw [fits_iff,fits_iff]
  constructor
  · rintro ⟨h,f,b⟩
    refine ⟨h ∘ ix,⟨f.anchor, f.ports, fun x => f.bound (ix x),?_⟩,(total h).symm ▸ b⟩
    intro e
    simpa [pack,ie,ix] using f.walls (ie e)
  · rintro ⟨h,f,b⟩
    refine ⟨h ∘ ix.symm,⟨?_,?_,fun x => f.bound _,?_⟩,?_⟩
    · simpa [pack,ix] using f.anchor
    · intro v
      simpa [pack,ix] using f.ports v
    · intro e
      simpa [pack,ix,ie] using f.walls (ie.symm e)
    · rw [total]
      simpa [Function.comp_assoc,ix] using b

end PEqualNP.Outside.L_lib_2931.Helpers

namespace PEqualNP.Outside.L_lib_2931.Helpers
open scoped Classical

theorem universal {n d r : Nat} (hd : 2 ≤ d) :
    ∃ N q, N ≤ Layout.limit n d r ∧ q ≤ Layout.limit n d r ∧
      ∃ G : Net (Fin n × Fin d) (Fin N) (Fin q), Host G r ∧
        ∀ A : Finset (Word n d), Covers A r → ∃ toll, ∀ S, Models G toll S ↔ Target A S := by
  classical
  let G := Layout.net n d r
  refine ⟨_,_,Layout.node_bound,Layout.edge_bound,pack G,pack_host G Layout.is_host,?_⟩
  intro A cover
  obtain ⟨b,un,nice⟩ := cover
  let e : Layout.Code r ≃ Fin (2^r) := (Fintype.equivFin _).trans (finCongr (by simp [Layout.Code]))
  let bank := fun c : Layout.Code r => b (e c)
  let tg := fun c => label hd (bank c) (nice (e c))
  let toll := Layout.fee bank tg
  refine ⟨toll ∘ (Fintype.equivFin _).symm,fun S => ?_⟩
  rw [pack_models]
  constructor
  · intro m
    obtain ⟨h,f,bd⟩ := (fits_iff G toll S).mp m
    obtain ⟨w,hw,agree⟩ := Layout.price_read bank tg (fun c => label_inj hd _ _) S h f bd
    exact ⟨w,(un w).mpr ⟨_,hw⟩,agree⟩
  · rintro ⟨w,hw,h⟩
    obtain ⟨j,hj⟩ := (un w).mp hw
    apply Layout.price_write bank (fun c => nice _) tg (e.symm j) S w _ h
    simpa [bank] using hj

end PEqualNP.Outside.L_lib_2931.Helpers

theorem PEqualNP.Outside.L_lib_2931 : (∀ n d r : Nat, 2 ≤ d →
  let V := Fin n × Fin d
  let W := Fin n → Fin d
  let target := fun (A : Finset W) (S : Finset V) =>
    ∃ w ∈ A, ∀ v ∈ S, w v.1 = v.2
  let cover := fun (A : Finset W) =>
    ∃ bank : Fin (2^r) → Finset W,
      (∀ w, w ∈ A ↔ ∃ j, w ∈ bank j) ∧
      ∀ j i, (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i) ∨
        (∀ u ∈ bank j, ∀ v ∈ bank j, u i = v i → u = v)
  let models := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4)
      (toll : Fin q → Int → Nat) (S : Finset V) =>
    ∃ (h : Fin N → Int) (f : Fin N → Nat → Fin 3) (mid : Fin q → Fin 3),
      h s = 0 ∧ (∀ v, h (port v) = (if v ∈ S then 2 else 0)) ∧
      (∀ i, f i 0 = 0 ∧ f i 12 = 0 ∧ (∀ t < 12, f i t ≠ f i (t+1)) ∧
        (∑ t ∈ Finset.range 12, if ((f i t).val+1) % 3 = (f i (t+1)).val
          then (1 : Int) else -1) = 6*h i) ∧
      (∀ e, mid e ≠ f (a e) 12 ∧ mid e ≠ f (b e) 12 ∧
        let d := h (b e)-h (a e)
        if kind e = 0 then d.natAbs ≤ 1 else if kind e = 1 then d.natAbs = 1
        else if kind e = 2 then d = 1 else d = 0) ∧
      (∑ e : Fin q, toll e (h (b e)-h (a e))) ≤ 1
  let host := fun (N q : Nat) (s : Fin N) (port : V → Fin N)
      (a b : Fin q → Fin N) (kind : Fin q → Fin 4) =>
    Function.Injective port ∧ (∀ i, port i ≠ s) ∧
    ∃ group : Fin N → Fin (r+1), group s = 0 ∧ (∀ i, group (port i) = 0) ∧
      let link := fun u v : Fin N => ∃ e, kind e ≠ 0 ∧
        ((a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u))
      ∀ u v, Relation.ReflTransGen link u v ↔ group u = group v
  let limit := 64*(n+1)*(d+1)*(r+d+2)*(2^r+1)
  (∃ N q : Nat, N ≤ limit ∧ q ≤ limit ∧ ∃ s port a b kind,
    host N q s port a b kind ∧ ∀ A : Finset W, cover A →
      ∃ toll, ∀ S, models N q s port a b kind toll S ↔ target A S) ∧
  (∀ N q s port a b kind, host N q s port a b kind → ∀ toll (A : Finset W),
    (∀ S, models N q s port a b kind toll S ↔ target A S) → cover A) ∧
  (cover Finset.univ ↔ d^(n-1) ≤ 2^r)) := by
  intro n d r hd V W target cover models host limit
  obtain ⟨N,q,bn,bq,G,hg,program⟩ := PEqualNP.Outside.L_lib_2931.Helpers.universal (n:=n) (r:=r) hd
  refine ⟨⟨N,q,bn,bq,G.s,G.port,G.a,G.b,G.kind,hg,?_⟩,?_,PEqualNP.Outside.L_lib_2931.Helpers.exact_cover hd⟩
  · intro A hc
    exact program A hc
  · intro N q s port a b kind hh toll A rep
    let G : PEqualNP.Outside.L_lib_2931.Helpers.Net (Fin n × Fin d) (Fin N) (Fin q) := ⟨s,port,a,b,kind⟩
    exact PEqualNP.Outside.L_lib_2931.Helpers.network_lower G hh toll A rep
