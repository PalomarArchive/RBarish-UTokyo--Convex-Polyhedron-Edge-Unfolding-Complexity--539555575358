module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokePackets
public import ConvexUnfolding.Nets.Fibers.FwdRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Quantitative first-order separation along source spokes

For either root, each source below a cut spoke contributes a positive
projection along every ray from that root to a positive source ordinate.
The signed increment for a retained spoke is zero.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.Hol

def sideFace (N r i : Nat) := if i<N then 2*i+r else 2*N
def rootPoint (r : Nat) : Point Rat := if r=0 then (0,0) else (1,0)
def rootSign (r : Nat) : Rat := if r=0 then 1 else -1

theorem projected_mass (r : Nat) (qz yz m κ : Rat) (hqa : 0<qz) (hya : 0<yz)
    (hm : 0<m) (hκ : m≤κ) :
    m/4≤ -(κ*dot (sub (1/2,qz) (rootPoint r)) (sub (rootPoint r) (1/2,yz))) := by
  have hp := Rat.mul_nonneg (Rat.le_of_lt hqa) (Rat.le_of_lt hya)
  have hk := Rat.mul_nonneg (show 0≤κ by grind) hp
  by_cases hr : r=0 <;> simp only [rootPoint,hr,ite_true,ite_false,sub,dot] <;> grind

theorem packet_holonomy (N i r : Nat) (hi : i<N) (hr : r<2) (P : Nat → Point Rat)
    (u : Nat → Nat → Point Rat) (rest : Nat → Nat → Nat) (l : List Nat)
    (shape : l=[285+i] ∨ 0<i ∧ l=[285+(i-1),285+i])
    (hbound : ∀ z∈l, ∀ w∈DS.nbS N z, w∉l → ¬(z=285+i ∧ w=r) →
      u (DS.lfP N rest z w) z=u (DS.lfP N rest w z) z ∧
      u (DS.lfP N rest z w) w=u (DS.lfP N rest w z) w)
    (hcomp : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), EdgeCompat P u (DS.lfP N rest) (285+j) w) :
    ∀ q p, Phi P u (DS.lfP N rest) q p (285+i) r= -qS P u (DS.lfP N rest) (DS.nbS N) l q p := by
  have hri (j : Nat) : r∈DS.nbS N (285+j) := by
    have hh : r=0 ∨ r=1 := by omega
    rcases hh with rfl|rfl
    · exact (DS.root_mem_nbS N j).1
    · exact (DS.root_mem_nbS N j).2
  have elements (z : Nat) (hz : z∈l) : ∃ j, j<N ∧ z=285+j := by
    rcases shape with rfl|⟨_,rfl⟩ <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    · exact ⟨i,hi,hz⟩
    · rcases hz with h|h
      · exact ⟨i-1,by omega,h⟩
      · exact ⟨i,hi,h⟩
  have hinc : 285+i∈l := by rcases shape with rfl|⟨_,rfl⟩ <;> simp
  have hout : r∉l := by intro h; obtain ⟨j,_,h⟩ := elements r h; omega
  have hnodup : l.Nodup := by
    rcases shape with rfl|⟨hip,rfl⟩ <;> simp <;> omega
  exact cut_holonomy P u (DS.lfP N rest) l hnodup (DS.nbS N)
    (fun z hz => by obtain ⟨a,ha,rfl⟩ := elements z hz; exact DS.nbS_nodup N a)
    (fun z hz => by obtain ⟨a,ha,rfl⟩ := elements z hz; exact DS.cyc_src N rest a ha)
    (fun z hz w hw hn => by
      obtain ⟨a,ha,rfl⟩ := elements z hz
      obtain ⟨b,hb,rfl⟩ := elements w hw
      rcases source_neighbors ha hn with he|he|he|⟨h,he⟩
      · unfold DS.prevS at he
        split at he
        · omega
        · have hab : a=b+1 := by omega
          subst a
          exact (DS.sym_src N b (by omega)).1
      · omega
      · omega
      · have hba : b=a+1 := by omega
        subst b
        exact (DS.sym_src N a (by omega)).2)
    (285+i) r hinc hout (hri i)
    hbound
    (fun z hz w hn _ => by
      obtain ⟨a,ha,rfl⟩ := elements z hz
      exact hcomp a ha w hn)

theorem packet_row (N : Nat) (mask ss bs : List Bool) (hlen : bs.length=ss.length)
    (hN : N=3*ss.length) (hmask : BE.SW N mask=srcWord ss bs)
    (i r : Nat) (hi : i<N) (hr : r<2) (P : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (rest : Nat → Nat → Nat) (m y : Rat) (hm : 0<m) (hy : 0<y) (hroot : P r=rootPoint r)
    (hs : ∀ j, j<N → ∃ z : Rat, 0<z ∧ P (285+j)=(1/2,z))
    (hκ : ∀ j, j<N → m≤kap P u (DS.lfP N rest) (285+j) (DS.nbS N (285+j)))
    (hcomp : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), EdgeCompat P u (DS.lfP N rest) (285+j) w)
    (hglue : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), ¬MC.Kmask N mask (285+j) w →
      u (DS.lfP N rest (285+j) w) (285+j)=u (DS.lfP N rest w (285+j)) (285+j) ∧
      u (DS.lfP N rest (285+j) w) w=u (DS.lfP N rest w (285+j)) w) :
    let q := sub (1/2,y) (P r)
    let D := det q (sub (u (DS.lfP N rest r (285+i)) r) (u (DS.lfP N rest (285+i) r) r))
    if bit (BE.SW N mask) (3*i+1+r) then D=0 else m/4≤D := by
  intro q D
  have hr01 : r=0 ∨ r=1 := by omega
  have hri (j : Nat) : r∈DS.nbS N (285+j) := by
    rcases hr01 with rfl|rfl
    · exact (DS.root_mem_nbS N j).1
    · exact (DS.root_mem_nbS N j).2
  cases hc : bit (BE.SW N mask) (3*i+1+r) with
  | true =>
    have hcut : ¬MC.Kmask N mask (285+i) r := by
      rcases hr01 with rfl|rfl
      · exact BE.x0_ok N mask i hi hc
      · exact BE.x1_ok N mask i hi hc
    have he := (hglue i hi r (hri i) hcut).2
    simp only [Bool.true_eq,ite_true,D,he,sub,det]; grind
  | false =>
    obtain ⟨l,shape,hbound⟩ := spoke_boundary N mask ss bs hlen hN hmask i r hi hr hc
    have qsum := packet_holonomy N i r hi hr P u rest l shape (fun z hz w hn hl hs => by
      have hel : ∃ j, j<N ∧ z=285+j := by
        rcases shape with rfl|⟨_,rfl⟩ <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        · exact ⟨i,hi,hz⟩
        · rcases hz with he|he
          · exact ⟨i-1,by omega,he⟩
          · exact ⟨i,hi,he⟩
      obtain ⟨a,ha,rfl⟩ := hel
      exact hglue a ha w hn (hbound _ hz w hn hl hs)) hcomp
    have he := FwdR.lemma611_row_y P u (DS.lfP N rest) (DS.nbS N) l (285+i) r qsum
      (hcomp i hi r (hri i)) q
    have term (a : Nat) (ha : a<N) : m/4≤
        -(kap P u (DS.lfP N rest) (285+a) (DS.nbS N (285+a))*dot q (sub (P r) (P (285+a)))) := by
      obtain ⟨z,hz,hp⟩ := hs a ha
      simp only [q,hroot,hp]
      exact projected_mass r y z m _ hy hz hm (hκ a ha)
    change m/4≤D
    dsimp only [D]
    rw [he]
    unfold qS
    rcases shape with rfl|⟨_,rfl⟩
    · simpa only [lsum,Rat.add_zero] using term i hi
    · simp only [lsum,Rat.add_zero]
      have ha := term i hi
      have hb := term (i-1) (by omega)
      grind

theorem signed_step (N r i : Nat) (hr : r<2) (hi : i<N) (rest : Nat → Nat → Nat)
    (q : Point Rat) (u : Nat → Nat → Point Rat) :
    rootSign r * det q (sub (u (sideFace N r i) r) (u (sideFace N r (i+1)) r))=
      det q (sub (u (DS.lfP N rest r (285+i)) r) (u (DS.lfP N rest (285+i) r) r)) := by
  have hh : r=0 ∨ r=1 := by omega
  rcases hh with rfl|rfl
  · simp only [sideFace,rootSign,hi,ite_true,Nat.add_zero,DS.sf1 N rest i hi,DS.sf3 N rest i hi,Rat.one_mul]
  · simp only [sideFace,rootSign,hi,ite_true,show ¬(1:Nat)=0 by decide,ite_false,DS.sf2 N rest i hi,
      DS.sf4 N rest i hi,sub,det]
    grind

#print axioms packet_row
end ConvexUnfolding.SectionK.SourceSpokes
