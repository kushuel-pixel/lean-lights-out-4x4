import LightsOutStructure

/-! The lower bound uses row elimination, reducing equal lamp patterns to
at most four free bits. All checks are by kernel reduction. -/
namespace LightsOutStructure
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def lin (a : Nat → Mask) (p : Mask) : Mask :=
  pick p 0 (a 0) ^^^
  pick p 1 (a 1) ^^^
  pick p 2 (a 2) ^^^
  pick p 3 (a 3) ^^^
  pick p 4 (a 4) ^^^
  pick p 5 (a 5) ^^^
  pick p 6 (a 6) ^^^
  pick p 7 (a 7) ^^^
  pick p 8 (a 8) ^^^
  pick p 9 (a 9) ^^^
  pick p 10 (a 10) ^^^
  pick p 11 (a 11) ^^^
  pick p 12 (a 12) ^^^
  pick p 13 (a 13) ^^^
  pick p 14 (a 14) ^^^
  pick p 15 (a 15)

private theorem lin_add_input (a : Nat → Mask) (p q : Mask) :
    lin a (p ^^^ q) = lin a p ^^^ lin a q := by
  simp only [lin, pick_linear]
  ac_rfl

private theorem lin_zero (a : Nat → Mask) : lin a 0#16 = 0#16 := by
  simp [lin, pick]

private theorem lin_pick (a : Nat → Mask) (p : Mask) (i : Nat) (c : Mask) :
    lin a (pick p i c) = pick p i (lin a c) := by
  unfold pick
  split
  · rfl
  · exact lin_zero a

private theorem lin_comp (a b : Nat → Mask) (p : Mask) :
    lin a (lin b p) = lin (fun i => lin a (b i)) p := by
  conv =>
    lhs
    arg 2
    unfold lin
  simp only [lin_add_input, lin_pick]
  rfl

private theorem pick_add_col (p : Mask) (i : Nat) (a b : Mask) :
    pick p i (a ^^^ b) = pick p i a ^^^ pick p i b := by
  unfold pick
  split <;> rfl

private theorem lin_add_col (a b : Nat → Mask) (p : Mask) :
    lin a p ^^^ lin b p = lin (fun i => a i ^^^ b i) p := by
  simp only [lin, pick_add_col]
  ac_rfl

private theorem get_pick (p : Mask) (j i : Nat) (c : Mask) :
    (pick p j c).getLsbD i = (p.getLsbD j && c.getLsbD i) := by
  unfold pick
  split <;> simp_all

private def units (i : Nat) : Mask := 1#16 <<< i

private theorem lin_id (p : Mask) : lin units p = p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases hi' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 0 = true from rfl),
      (show (units 1).getLsbD 0 = false from rfl),
      (show (units 2).getLsbD 0 = false from rfl),
      (show (units 3).getLsbD 0 = false from rfl),
      (show (units 4).getLsbD 0 = false from rfl),
      (show (units 5).getLsbD 0 = false from rfl),
      (show (units 6).getLsbD 0 = false from rfl),
      (show (units 7).getLsbD 0 = false from rfl),
      (show (units 8).getLsbD 0 = false from rfl),
      (show (units 9).getLsbD 0 = false from rfl),
      (show (units 10).getLsbD 0 = false from rfl),
      (show (units 11).getLsbD 0 = false from rfl),
      (show (units 12).getLsbD 0 = false from rfl),
      (show (units 13).getLsbD 0 = false from rfl),
      (show (units 14).getLsbD 0 = false from rfl),
      (show (units 15).getLsbD 0 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 1 = false from rfl),
      (show (units 1).getLsbD 1 = true from rfl),
      (show (units 2).getLsbD 1 = false from rfl),
      (show (units 3).getLsbD 1 = false from rfl),
      (show (units 4).getLsbD 1 = false from rfl),
      (show (units 5).getLsbD 1 = false from rfl),
      (show (units 6).getLsbD 1 = false from rfl),
      (show (units 7).getLsbD 1 = false from rfl),
      (show (units 8).getLsbD 1 = false from rfl),
      (show (units 9).getLsbD 1 = false from rfl),
      (show (units 10).getLsbD 1 = false from rfl),
      (show (units 11).getLsbD 1 = false from rfl),
      (show (units 12).getLsbD 1 = false from rfl),
      (show (units 13).getLsbD 1 = false from rfl),
      (show (units 14).getLsbD 1 = false from rfl),
      (show (units 15).getLsbD 1 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 2 = false from rfl),
      (show (units 1).getLsbD 2 = false from rfl),
      (show (units 2).getLsbD 2 = true from rfl),
      (show (units 3).getLsbD 2 = false from rfl),
      (show (units 4).getLsbD 2 = false from rfl),
      (show (units 5).getLsbD 2 = false from rfl),
      (show (units 6).getLsbD 2 = false from rfl),
      (show (units 7).getLsbD 2 = false from rfl),
      (show (units 8).getLsbD 2 = false from rfl),
      (show (units 9).getLsbD 2 = false from rfl),
      (show (units 10).getLsbD 2 = false from rfl),
      (show (units 11).getLsbD 2 = false from rfl),
      (show (units 12).getLsbD 2 = false from rfl),
      (show (units 13).getLsbD 2 = false from rfl),
      (show (units 14).getLsbD 2 = false from rfl),
      (show (units 15).getLsbD 2 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 3 = false from rfl),
      (show (units 1).getLsbD 3 = false from rfl),
      (show (units 2).getLsbD 3 = false from rfl),
      (show (units 3).getLsbD 3 = true from rfl),
      (show (units 4).getLsbD 3 = false from rfl),
      (show (units 5).getLsbD 3 = false from rfl),
      (show (units 6).getLsbD 3 = false from rfl),
      (show (units 7).getLsbD 3 = false from rfl),
      (show (units 8).getLsbD 3 = false from rfl),
      (show (units 9).getLsbD 3 = false from rfl),
      (show (units 10).getLsbD 3 = false from rfl),
      (show (units 11).getLsbD 3 = false from rfl),
      (show (units 12).getLsbD 3 = false from rfl),
      (show (units 13).getLsbD 3 = false from rfl),
      (show (units 14).getLsbD 3 = false from rfl),
      (show (units 15).getLsbD 3 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 4 = false from rfl),
      (show (units 1).getLsbD 4 = false from rfl),
      (show (units 2).getLsbD 4 = false from rfl),
      (show (units 3).getLsbD 4 = false from rfl),
      (show (units 4).getLsbD 4 = true from rfl),
      (show (units 5).getLsbD 4 = false from rfl),
      (show (units 6).getLsbD 4 = false from rfl),
      (show (units 7).getLsbD 4 = false from rfl),
      (show (units 8).getLsbD 4 = false from rfl),
      (show (units 9).getLsbD 4 = false from rfl),
      (show (units 10).getLsbD 4 = false from rfl),
      (show (units 11).getLsbD 4 = false from rfl),
      (show (units 12).getLsbD 4 = false from rfl),
      (show (units 13).getLsbD 4 = false from rfl),
      (show (units 14).getLsbD 4 = false from rfl),
      (show (units 15).getLsbD 4 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 5 = false from rfl),
      (show (units 1).getLsbD 5 = false from rfl),
      (show (units 2).getLsbD 5 = false from rfl),
      (show (units 3).getLsbD 5 = false from rfl),
      (show (units 4).getLsbD 5 = false from rfl),
      (show (units 5).getLsbD 5 = true from rfl),
      (show (units 6).getLsbD 5 = false from rfl),
      (show (units 7).getLsbD 5 = false from rfl),
      (show (units 8).getLsbD 5 = false from rfl),
      (show (units 9).getLsbD 5 = false from rfl),
      (show (units 10).getLsbD 5 = false from rfl),
      (show (units 11).getLsbD 5 = false from rfl),
      (show (units 12).getLsbD 5 = false from rfl),
      (show (units 13).getLsbD 5 = false from rfl),
      (show (units 14).getLsbD 5 = false from rfl),
      (show (units 15).getLsbD 5 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 6 = false from rfl),
      (show (units 1).getLsbD 6 = false from rfl),
      (show (units 2).getLsbD 6 = false from rfl),
      (show (units 3).getLsbD 6 = false from rfl),
      (show (units 4).getLsbD 6 = false from rfl),
      (show (units 5).getLsbD 6 = false from rfl),
      (show (units 6).getLsbD 6 = true from rfl),
      (show (units 7).getLsbD 6 = false from rfl),
      (show (units 8).getLsbD 6 = false from rfl),
      (show (units 9).getLsbD 6 = false from rfl),
      (show (units 10).getLsbD 6 = false from rfl),
      (show (units 11).getLsbD 6 = false from rfl),
      (show (units 12).getLsbD 6 = false from rfl),
      (show (units 13).getLsbD 6 = false from rfl),
      (show (units 14).getLsbD 6 = false from rfl),
      (show (units 15).getLsbD 6 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 7 = false from rfl),
      (show (units 1).getLsbD 7 = false from rfl),
      (show (units 2).getLsbD 7 = false from rfl),
      (show (units 3).getLsbD 7 = false from rfl),
      (show (units 4).getLsbD 7 = false from rfl),
      (show (units 5).getLsbD 7 = false from rfl),
      (show (units 6).getLsbD 7 = false from rfl),
      (show (units 7).getLsbD 7 = true from rfl),
      (show (units 8).getLsbD 7 = false from rfl),
      (show (units 9).getLsbD 7 = false from rfl),
      (show (units 10).getLsbD 7 = false from rfl),
      (show (units 11).getLsbD 7 = false from rfl),
      (show (units 12).getLsbD 7 = false from rfl),
      (show (units 13).getLsbD 7 = false from rfl),
      (show (units 14).getLsbD 7 = false from rfl),
      (show (units 15).getLsbD 7 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 8 = false from rfl),
      (show (units 1).getLsbD 8 = false from rfl),
      (show (units 2).getLsbD 8 = false from rfl),
      (show (units 3).getLsbD 8 = false from rfl),
      (show (units 4).getLsbD 8 = false from rfl),
      (show (units 5).getLsbD 8 = false from rfl),
      (show (units 6).getLsbD 8 = false from rfl),
      (show (units 7).getLsbD 8 = false from rfl),
      (show (units 8).getLsbD 8 = true from rfl),
      (show (units 9).getLsbD 8 = false from rfl),
      (show (units 10).getLsbD 8 = false from rfl),
      (show (units 11).getLsbD 8 = false from rfl),
      (show (units 12).getLsbD 8 = false from rfl),
      (show (units 13).getLsbD 8 = false from rfl),
      (show (units 14).getLsbD 8 = false from rfl),
      (show (units 15).getLsbD 8 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 9 = false from rfl),
      (show (units 1).getLsbD 9 = false from rfl),
      (show (units 2).getLsbD 9 = false from rfl),
      (show (units 3).getLsbD 9 = false from rfl),
      (show (units 4).getLsbD 9 = false from rfl),
      (show (units 5).getLsbD 9 = false from rfl),
      (show (units 6).getLsbD 9 = false from rfl),
      (show (units 7).getLsbD 9 = false from rfl),
      (show (units 8).getLsbD 9 = false from rfl),
      (show (units 9).getLsbD 9 = true from rfl),
      (show (units 10).getLsbD 9 = false from rfl),
      (show (units 11).getLsbD 9 = false from rfl),
      (show (units 12).getLsbD 9 = false from rfl),
      (show (units 13).getLsbD 9 = false from rfl),
      (show (units 14).getLsbD 9 = false from rfl),
      (show (units 15).getLsbD 9 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 10 = false from rfl),
      (show (units 1).getLsbD 10 = false from rfl),
      (show (units 2).getLsbD 10 = false from rfl),
      (show (units 3).getLsbD 10 = false from rfl),
      (show (units 4).getLsbD 10 = false from rfl),
      (show (units 5).getLsbD 10 = false from rfl),
      (show (units 6).getLsbD 10 = false from rfl),
      (show (units 7).getLsbD 10 = false from rfl),
      (show (units 8).getLsbD 10 = false from rfl),
      (show (units 9).getLsbD 10 = false from rfl),
      (show (units 10).getLsbD 10 = true from rfl),
      (show (units 11).getLsbD 10 = false from rfl),
      (show (units 12).getLsbD 10 = false from rfl),
      (show (units 13).getLsbD 10 = false from rfl),
      (show (units 14).getLsbD 10 = false from rfl),
      (show (units 15).getLsbD 10 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 11 = false from rfl),
      (show (units 1).getLsbD 11 = false from rfl),
      (show (units 2).getLsbD 11 = false from rfl),
      (show (units 3).getLsbD 11 = false from rfl),
      (show (units 4).getLsbD 11 = false from rfl),
      (show (units 5).getLsbD 11 = false from rfl),
      (show (units 6).getLsbD 11 = false from rfl),
      (show (units 7).getLsbD 11 = false from rfl),
      (show (units 8).getLsbD 11 = false from rfl),
      (show (units 9).getLsbD 11 = false from rfl),
      (show (units 10).getLsbD 11 = false from rfl),
      (show (units 11).getLsbD 11 = true from rfl),
      (show (units 12).getLsbD 11 = false from rfl),
      (show (units 13).getLsbD 11 = false from rfl),
      (show (units 14).getLsbD 11 = false from rfl),
      (show (units 15).getLsbD 11 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 12 = false from rfl),
      (show (units 1).getLsbD 12 = false from rfl),
      (show (units 2).getLsbD 12 = false from rfl),
      (show (units 3).getLsbD 12 = false from rfl),
      (show (units 4).getLsbD 12 = false from rfl),
      (show (units 5).getLsbD 12 = false from rfl),
      (show (units 6).getLsbD 12 = false from rfl),
      (show (units 7).getLsbD 12 = false from rfl),
      (show (units 8).getLsbD 12 = false from rfl),
      (show (units 9).getLsbD 12 = false from rfl),
      (show (units 10).getLsbD 12 = false from rfl),
      (show (units 11).getLsbD 12 = false from rfl),
      (show (units 12).getLsbD 12 = true from rfl),
      (show (units 13).getLsbD 12 = false from rfl),
      (show (units 14).getLsbD 12 = false from rfl),
      (show (units 15).getLsbD 12 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 13 = false from rfl),
      (show (units 1).getLsbD 13 = false from rfl),
      (show (units 2).getLsbD 13 = false from rfl),
      (show (units 3).getLsbD 13 = false from rfl),
      (show (units 4).getLsbD 13 = false from rfl),
      (show (units 5).getLsbD 13 = false from rfl),
      (show (units 6).getLsbD 13 = false from rfl),
      (show (units 7).getLsbD 13 = false from rfl),
      (show (units 8).getLsbD 13 = false from rfl),
      (show (units 9).getLsbD 13 = false from rfl),
      (show (units 10).getLsbD 13 = false from rfl),
      (show (units 11).getLsbD 13 = false from rfl),
      (show (units 12).getLsbD 13 = false from rfl),
      (show (units 13).getLsbD 13 = true from rfl),
      (show (units 14).getLsbD 13 = false from rfl),
      (show (units 15).getLsbD 13 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 14 = false from rfl),
      (show (units 1).getLsbD 14 = false from rfl),
      (show (units 2).getLsbD 14 = false from rfl),
      (show (units 3).getLsbD 14 = false from rfl),
      (show (units 4).getLsbD 14 = false from rfl),
      (show (units 5).getLsbD 14 = false from rfl),
      (show (units 6).getLsbD 14 = false from rfl),
      (show (units 7).getLsbD 14 = false from rfl),
      (show (units 8).getLsbD 14 = false from rfl),
      (show (units 9).getLsbD 14 = false from rfl),
      (show (units 10).getLsbD 14 = false from rfl),
      (show (units 11).getLsbD 14 = false from rfl),
      (show (units 12).getLsbD 14 = false from rfl),
      (show (units 13).getLsbD 14 = false from rfl),
      (show (units 14).getLsbD 14 = true from rfl),
      (show (units 15).getLsbD 14 = false from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]
  · simp only [lin, BitVec.getLsbD_xor, get_pick,
      (show (units 0).getLsbD 15 = false from rfl),
      (show (units 1).getLsbD 15 = false from rfl),
      (show (units 2).getLsbD 15 = false from rfl),
      (show (units 3).getLsbD 15 = false from rfl),
      (show (units 4).getLsbD 15 = false from rfl),
      (show (units 5).getLsbD 15 = false from rfl),
      (show (units 6).getLsbD 15 = false from rfl),
      (show (units 7).getLsbD 15 = false from rfl),
      (show (units 8).getLsbD 15 = false from rfl),
      (show (units 9).getLsbD 15 = false from rfl),
      (show (units 10).getLsbD 15 = false from rfl),
      (show (units 11).getLsbD 15 = false from rfl),
      (show (units 12).getLsbD 15 = false from rfl),
      (show (units 13).getLsbD 15 = false from rfl),
      (show (units 14).getLsbD 15 = false from rfl),
      (show (units 15).getLsbD 15 = true from rfl),
      Bool.and_false, Bool.and_true, Bool.xor_false, Bool.false_xor]

private theorem pick_zero (p : Mask) (i : Nat) : pick p i 0#16 = 0#16 := by
  unfold pick
  split <;> rfl

private theorem inactive {m q : Mask} {i : Nat}
    (hq : q &&& m = q) (hm : m.getLsbD i = false) : q.getLsbD i = false := by
  have h := congrArg (fun p : Mask => p.getLsbD i) hq
  simpa only [BitVec.getLsbD_and, hm, Bool.and_false] using h.symm

-- full: columns of the board, a row-elimination decoder and its free-bit correction.
private def fullCols : Nat → Mask := fun i => (#[19#16, 39#16, 78#16, 140#16, 305#16, 626#16, 1252#16, 2248#16, 4880#16, 10016#16, 20032#16, 35968#16, 12544#16, 29184#16, 58368#16, 51200#16] : Array Mask)[i]!
private def fullDecode : Nat → Mask := fun i => (#[3667#16, 2951#16, 3358#16, 1964#16, 1493#16, 2248#16, 305#16, 2746#16, 862#16, 1931#16, 3613#16, 3239#16, 0#16, 0#16, 0#16, 0#16] : Array Mask)[i]!
private def fullFree : Nat → Mask := fun i => (#[0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 4958#16, 10123#16, 19997#16, 36007#16] : Array Mask)[i]!

private theorem full_as_lin (p : Mask) : full p = lin fullCols p := by
  rfl

private theorem full_reconstruct (q : Mask) :
    lin fullDecode (full q) ^^^ lin fullFree q = q := by
  rw [full_as_lin, lin_comp, lin_add_col]
  calc
    _ = lin units q := by rfl
    _ = q := lin_id q

theorem full_kernel_lower (q : Mask) (hq : q &&& 65535#16 = q)
    (heq : full q = full 445#16) : 7 ≤ weight q := by
  have hrec := full_reconstruct q
  rw [heq] at hrec
  conv =>
    rhs
    rw [← hrec]
  skip
  change 7 ≤ weight
    (lin fullDecode (full 445#16) ^^^
      (pick q 0 0#16 ^^^ pick q 1 0#16 ^^^ pick q 2 0#16 ^^^ pick q 3 0#16 ^^^ pick q 4 0#16 ^^^ pick q 5 0#16 ^^^ pick q 6 0#16 ^^^ pick q 7 0#16 ^^^ pick q 8 0#16 ^^^ pick q 9 0#16 ^^^ pick q 10 0#16 ^^^ pick q 11 0#16 ^^^ pick q 12 4958#16 ^^^ pick q 13 10123#16 ^^^ pick q 14 19997#16 ^^^ pick q 15 36007#16))
  simp only [pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  unfold pick
  cases h12 : q.getLsbD 12 <;> cases h13 : q.getLsbD 13 <;> cases h14 : q.getLsbD 14 <;> cases h15 : q.getLsbD 15
  all_goals decide +kernel

theorem full_kernel_exact :
    (∀ p : Mask, p &&& 65535#16 = p → ∃ q : Mask,
      q &&& 65535#16 = q ∧ full q = full p ∧ weight q ≤ 7) ∧
    (∃ p : Mask, p &&& 65535#16 = p ∧
      ∀ q : Mask, q &&& 65535#16 = q → full q = full p → 7 ≤ weight q) :=
  ⟨full_structural_upper, 445#16, by decide +kernel, full_kernel_lower⟩

#print axioms full_kernel_exact

-- corner: columns of the board, a row-elimination decoder and its free-bit correction.
private def cornerCols : Nat → Mask := fun i => (#[0#16, 38#16, 78#16, 140#16, 304#16, 626#16, 1252#16, 2248#16, 4880#16, 10016#16, 20032#16, 35968#16, 12544#16, 29184#16, 58368#16, 51200#16] : Array Mask)[i]!
private def cornerDecode : Nat → Mask := fun i => (#[0#16, 1492#16, 3358#16, 11892#16, 8798#16, 2248#16, 9914#16, 9058#16, 10886#16, 2520#16, 78#16, 11052#16, 0#16, 10712#16, 0#16, 0#16] : Array Mask)[i]!
private def cornerFree : Nat → Mask := fun i => (#[1#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 4958#16, 0#16, 27030#16, 43820#16] : Array Mask)[i]!

private theorem corner_as_lin (p : Mask) : corner p = lin cornerCols p := by
  unfold lin corner
  have hz : cornerCols 0 = 0#16 := rfl
  simp only [hz, pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  rfl

private theorem corner_reconstruct (q : Mask) :
    lin cornerDecode (corner q) ^^^ lin cornerFree q = q := by
  rw [corner_as_lin, lin_comp, lin_add_col]
  calc
    _ = lin units q := by rfl
    _ = q := lin_id q

theorem corner_kernel_lower (q : Mask) (hq : q &&& 65534#16 = q)
    (heq : corner q = corner 3310#16) : 8 ≤ weight q := by
  have hrec := corner_reconstruct q
  rw [heq] at hrec
  conv =>
    rhs
    rw [← hrec]
  have hh : q.getLsbD 0 = false := inactive hq rfl
  change 8 ≤ weight
    (lin cornerDecode (corner 3310#16) ^^^
      (pick q 0 1#16 ^^^ pick q 1 0#16 ^^^ pick q 2 0#16 ^^^ pick q 3 0#16 ^^^ pick q 4 0#16 ^^^ pick q 5 0#16 ^^^ pick q 6 0#16 ^^^ pick q 7 0#16 ^^^ pick q 8 0#16 ^^^ pick q 9 0#16 ^^^ pick q 10 0#16 ^^^ pick q 11 0#16 ^^^ pick q 12 4958#16 ^^^ pick q 13 0#16 ^^^ pick q 14 27030#16 ^^^ pick q 15 43820#16))
  simp only [pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  unfold pick
  cases h12 : q.getLsbD 12 <;> cases h14 : q.getLsbD 14 <;> cases h15 : q.getLsbD 15
  all_goals simp only [h12, h14, h15, hh] <;> decide +kernel

theorem corner_kernel_exact :
    (∀ p : Mask, p &&& 65534#16 = p → ∃ q : Mask,
      q &&& 65534#16 = q ∧ corner q = corner p ∧ weight q ≤ 8) ∧
    (∃ p : Mask, p &&& 65534#16 = p ∧
      ∀ q : Mask, q &&& 65534#16 = q → corner q = corner p → 8 ≤ weight q) :=
  ⟨corner_structural_upper, 3310#16, by decide +kernel, corner_kernel_lower⟩

#print axioms corner_kernel_exact

-- edge: columns of the board, a row-elimination decoder and its free-bit correction.
private def edgeCols : Nat → Mask := fun i => (#[17#16, 0#16, 76#16, 140#16, 305#16, 624#16, 1252#16, 2248#16, 4880#16, 10016#16, 20032#16, 35968#16, 12544#16, 29184#16, 58368#16, 51200#16] : Array Mask)[i]!
private def edgeDecode : Nat → Mask := fun i => (#[7437#16, 0#16, 1689#16, 8053#16, 7436#16, 2248#16, 6632#16, 6628#16, 2265#16, 3084#16, 3613#16, 8185#16, 6361#16, 0#16, 0#16, 0#16] : Array Mask)[i]!
private def edgeFree : Nat → Mask := fun i => (#[0#16, 2#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 13525#16, 19997#16, 40953#16] : Array Mask)[i]!

private theorem edge_as_lin (p : Mask) : edge p = lin edgeCols p := by
  unfold lin edge
  have hz : edgeCols 1 = 0#16 := rfl
  simp only [hz, pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  rfl

private theorem edge_reconstruct (q : Mask) :
    lin edgeDecode (edge q) ^^^ lin edgeFree q = q := by
  rw [edge_as_lin, lin_comp, lin_add_col]
  calc
    _ = lin units q := by rfl
    _ = q := lin_id q

theorem edge_kernel_lower (q : Mask) (hq : q &&& 65533#16 = q)
    (heq : edge q = edge 381#16) : 7 ≤ weight q := by
  have hrec := edge_reconstruct q
  rw [heq] at hrec
  conv =>
    rhs
    rw [← hrec]
  have hh : q.getLsbD 1 = false := inactive hq rfl
  change 7 ≤ weight
    (lin edgeDecode (edge 381#16) ^^^
      (pick q 0 0#16 ^^^ pick q 1 2#16 ^^^ pick q 2 0#16 ^^^ pick q 3 0#16 ^^^ pick q 4 0#16 ^^^ pick q 5 0#16 ^^^ pick q 6 0#16 ^^^ pick q 7 0#16 ^^^ pick q 8 0#16 ^^^ pick q 9 0#16 ^^^ pick q 10 0#16 ^^^ pick q 11 0#16 ^^^ pick q 12 0#16 ^^^ pick q 13 13525#16 ^^^ pick q 14 19997#16 ^^^ pick q 15 40953#16))
  simp only [pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  unfold pick
  cases h13 : q.getLsbD 13 <;> cases h14 : q.getLsbD 14 <;> cases h15 : q.getLsbD 15
  all_goals simp only [h13, h14, h15, hh] <;> decide +kernel

theorem edge_kernel_exact :
    (∀ p : Mask, p &&& 65533#16 = p → ∃ q : Mask,
      q &&& 65533#16 = q ∧ edge q = edge p ∧ weight q ≤ 7) ∧
    (∃ p : Mask, p &&& 65533#16 = p ∧
      ∀ q : Mask, q &&& 65533#16 = q → edge q = edge p → 7 ≤ weight q) :=
  ⟨edge_structural_upper, 381#16, by decide +kernel, edge_kernel_lower⟩

#print axioms edge_kernel_exact

-- inside: columns of the board, a row-elimination decoder and its free-bit correction.
private def insideCols : Nat → Mask := fun i => (#[19#16, 7#16, 78#16, 140#16, 273#16, 0#16, 1220#16, 2248#16, 4880#16, 9984#16, 20032#16, 35968#16, 12544#16, 29184#16, 58368#16, 51200#16] : Array Mask)[i]!
private def insideDecode : Nat → Mask := fun i => (#[1691#16, 847#16, 1494#16, 35595#16, 1493#16, 0#16, 36246#16, 36565#16, 862#16, 1931#16, 1749#16, 35016#16, 0#16, 0#16, 0#16, 2248#16] : Array Mask)[i]!
private def insideFree : Nat → Mask := fun i => (#[0#16, 0#16, 0#16, 0#16, 0#16, 32#16, 0#16, 0#16, 0#16, 0#16, 0#16, 0#16, 4958#16, 10123#16, 19997#16, 0#16] : Array Mask)[i]!

private theorem inside_as_lin (p : Mask) : inside p = lin insideCols p := by
  unfold lin inside
  have hz : insideCols 5 = 0#16 := rfl
  simp only [hz, pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  rfl

private theorem inside_reconstruct (q : Mask) :
    lin insideDecode (inside q) ^^^ lin insideFree q = q := by
  rw [inside_as_lin, lin_comp, lin_add_col]
  calc
    _ = lin units q := by rfl
    _ = q := lin_id q

theorem inside_kernel_lower (q : Mask) (hq : q &&& 65503#16 = q)
    (heq : inside q = inside 35023#16) : 8 ≤ weight q := by
  have hrec := inside_reconstruct q
  rw [heq] at hrec
  conv =>
    rhs
    rw [← hrec]
  have hh : q.getLsbD 5 = false := inactive hq rfl
  change 8 ≤ weight
    (lin insideDecode (inside 35023#16) ^^^
      (pick q 0 0#16 ^^^ pick q 1 0#16 ^^^ pick q 2 0#16 ^^^ pick q 3 0#16 ^^^ pick q 4 0#16 ^^^ pick q 5 32#16 ^^^ pick q 6 0#16 ^^^ pick q 7 0#16 ^^^ pick q 8 0#16 ^^^ pick q 9 0#16 ^^^ pick q 10 0#16 ^^^ pick q 11 0#16 ^^^ pick q 12 4958#16 ^^^ pick q 13 10123#16 ^^^ pick q 14 19997#16 ^^^ pick q 15 0#16))
  simp only [pick_zero, BitVec.zero_xor, BitVec.xor_zero]
  unfold pick
  cases h12 : q.getLsbD 12 <;> cases h13 : q.getLsbD 13 <;> cases h14 : q.getLsbD 14
  all_goals simp only [h12, h13, h14, hh] <;> decide +kernel

theorem inside_kernel_exact :
    (∀ p : Mask, p &&& 65503#16 = p → ∃ q : Mask,
      q &&& 65503#16 = q ∧ inside q = inside p ∧ weight q ≤ 8) ∧
    (∃ p : Mask, p &&& 65503#16 = p ∧
      ∀ q : Mask, q &&& 65503#16 = q → inside q = inside p → 8 ≤ weight q) :=
  ⟨inside_structural_upper, 35023#16, by decide +kernel, inside_kernel_lower⟩

#print axioms inside_kernel_exact

end LightsOutStructure
