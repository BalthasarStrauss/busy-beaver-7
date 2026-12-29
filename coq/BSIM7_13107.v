(* BSIM7_13107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227204181965834 ops=40038581 p=12 *)
Lemma bsim_13107_00 : halts (TM_from_str "1RB0RE_1RC1RA_1LD1LB_1LF1LA_1RA0LD_1LG0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40038597). vm_cast_no_check (eq_refl (Some true)). Qed.
