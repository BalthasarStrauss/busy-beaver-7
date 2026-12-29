(* BSIM7_12664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=45250109239 ops=26777867 p=12 *)
Lemma bsim_12664_00 : ~ halts (TM_from_str "1RB0LF_1LC1RF_1RD0LB_0RG1LE_0LD1LA_0RB0RC_0LE---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 26777883). vm_cast_no_check (eq_refl (Some false)). Qed.
