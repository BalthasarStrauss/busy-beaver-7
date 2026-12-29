(* BSIM7_7045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18676107995 ops=254553057 p=8 *)
Lemma bsim_7045_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD1LB_1RA0LE_1LC1LF_0RC1LG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 254553073). vm_cast_no_check (eq_refl (Some true)). Qed.
