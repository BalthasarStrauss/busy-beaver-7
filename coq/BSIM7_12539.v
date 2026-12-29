(* BSIM7_12539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64758849565229 ops=34483209 p=4 *)
Lemma bsim_12539_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE0LB_1RB0LF_1RB0LG_0RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34483225). vm_cast_no_check (eq_refl (Some true)). Qed.
