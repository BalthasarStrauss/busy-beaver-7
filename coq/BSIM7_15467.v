(* BSIM7_15467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184531479399 ops=21561517 p=12 *)
Lemma bsim_15467_00 : halts (TM_from_str "1RB0LF_0LC0RC_1RE0RD_1RC1RG_1LA0RC_1LA0LB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21561533). vm_cast_no_check (eq_refl (Some true)). Qed.
