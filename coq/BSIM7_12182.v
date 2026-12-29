(* BSIM7_12182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173202013778830 ops=33315629 p=12 *)
Lemma bsim_12182_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LF0RD_1RB1LE_0LB0LG_1LD0LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33315645). vm_cast_no_check (eq_refl (Some true)). Qed.
