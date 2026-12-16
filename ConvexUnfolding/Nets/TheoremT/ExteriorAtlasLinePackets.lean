module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Modular supporting lines for open rank intervals

Each packed word holds sixteen points. The checker reads each word once for
the part of the open interval that it covers. Its conclusion is the original
incidence check on every rank in that interval.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def packedLocation (w : Nat) : Int × Int :=
  let a := w % 2^53
  (((a >>> 13)%1048576 : Nat),(a >>> 33 : Nat))

def atlasWord (m : Nat) := ((FastTable.ag ((FastTable.ag entries (m/16)).getD #[]) (m%16))).getD 0

theorem residue_word (i : Nat) : residues i=packedLocation (atlasWord (i/16) >>> (53*(i%16))) := by
  dsimp only [residues,entryAt,unpack,atlasWord,packedLocation]
  rw [show i/16/16=i/256 by omega]

def areaForm (x y c : Int) (p : Int × Int) := x*p.1+y*p.2+c

def inWord (x y c : Int) (len w : Nat) : Bool := match len with
  | 0 => true
  | n+1 => (areaForm x y c (packedLocation w)%1048573 != 0) && inWord x y c n (w >>> 53)

theorem inWord_spec {x y c : Int} {len w : Nat} (h : inWord x y c len w=true)
    (i : Nat) (hi : i<len) : areaForm x y c (packedLocation (w >>> (53*i))) % 1048573≠0 := by
  induction len generalizing i w with
  | zero => omega
  | succ n ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero => exact bne_iff_ne.mp ha
    | succ i =>
      rw [show 53*(i+1)=53+53*i by omega,Nat.shiftRight_add]
      exact ih hb i (by omega)

def wordChunk (lo hi m : Nat) (x y c : Int) : Bool :=
  let first := max (16*m) lo
  let stop := min (16*m+16) hi
  inWord x y c (stop-first) ((atlasWord m) >>> (53*(first-16*m)))

def wordInterval (lo hi : Nat) (x y c : Int) : Bool :=
  (List.range' (lo/16) ((hi+15)/16-lo/16)).all (fun m => wordChunk lo hi m x y c)

theorem wordInterval_spec {lo hi : Nat} {x y c : Int} (h : wordInterval lo hi x y c=true)
    (i : Nat) (hl : lo≤i) (hr : i<hi) : areaForm x y c (residues i)%1048573≠0 := by
  let m := i/16
  let first := max (16*m) lo
  let stop := min (16*m+16) hi
  have hm : m∈List.range' (lo/16) ((hi+15)/16-lo/16) :=
    List.mem_range'_1.mpr (by dsimp [m]; omega)
  have hw := List.all_eq_true.mp h m hm
  have hstart : 16*m≤first ∧ first≤i := by dsimp [first,m]; omega
  have hstop : i<stop := by dsimp [stop,m]; omega
  have hmod : i%16=i-16*m := by dsimp [m]; omega
  have hz := inWord_spec hw (i-first) (show i-first<stop-first by omega)
  rw [residue_word,hmod,show 53*(i-16*m)=53*(first-16*m)+53*(i-first) by omega,Nat.shiftRight_add]
  exact hz

theorem segment_from_words (a b : Nat) (u v : Int × Int) (x y c : Int)
    (hu : residues (min a b)=u) (hv : residues (max a b)=v)
    (hh : x=u.2-v.2 ∧ y=v.1-u.1 ∧ c= -(x*u.1+y*u.2))
    (hw : wordInterval (min a b+1) (max a b) x y c=true) : segmentCheck a b=true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨lo,up⟩ := List.mem_range'_1.mp hi
  apply bne_iff_ne.mpr
  have h := wordInterval_spec hw i lo (by omega)
  rw [hu,hv]
  have eqn : areaI u v (residues i)=areaForm x y c (residues i) := by
    obtain ⟨rfl,rfl,rfl⟩ := hh
    simp only [areaI,areaForm]
    grind
  rwa [eqn]


def groupedSegment (a b : Nat) : Bool :=
  let lo := min a b
  let hi := max a b
  let u := residues lo
  let v := residues hi
  let x := u.2-v.2
  let y := v.1-u.1
  wordInterval (lo+1) hi x y (-(x*u.1+y*u.2))

theorem grouped_segment (a b : Nat) (h : groupedSegment a b=true) : segmentCheck a b=true :=
  segment_from_words a b _ _ _ _ _ rfl rfl ⟨rfl,rfl,rfl⟩ h

def groupedEdge (j z : Nat) : Bool :=
  let e := lk 64 CE (0,0) z
  if slotValid j e.1 && slotValid j e.2 && !(j==5 && e==(7,8)) then
    groupedSegment (rankAt j e.1) (rankAt j e.2)
  else true

theorem grouped_edge (j z : Nat) (h : groupedEdge j z=true) : edgeCheck j z=true := by
  unfold groupedEdge at h
  unfold edgeCheck
  dsimp only at h ⊢
  split <;> rename_i htest
  · rw [if_pos htest] at h
    exact grouped_segment _ _ h
  · rfl

theorem grouped_part (j a n : Nat) (h : partCheck (groupedEdge j) a n=true) :
    partCheck (edgeCheck j) a n=true := by
  apply List.all_eq_true.mpr
  intro i hi
  exact grouped_edge j i (List.all_eq_true.mp h i hi)

#print axioms grouped_part
end ConvexUnfolding.SectionK.ExteriorAtlas
