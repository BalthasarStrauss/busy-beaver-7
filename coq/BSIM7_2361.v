(* BSIM7_2361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=460652280161 ops=32815535 p=8 *)
Lemma bsim_2361_00 : halts (TM_from_str "1RB0RF_1LC1LE_1RD0LB_1RA0RC_1LC0RC_1RA0RG_0RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 32815551). vm_cast_no_check (eq_refl (Some true)). Qed.
