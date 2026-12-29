(* BSIM7_146.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17023116659 ops=535579 p=8 *)
Lemma bsim_146_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0LC_1LC1LD_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535595). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931863 ops=535579 p=8 *)
Lemma bsim_146_01 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535595). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931863 ops=535579 p=8 *)
Lemma bsim_146_02 : halts (TM_from_str "1RB1RG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535595). vm_cast_no_check (eq_refl (Some true)). Qed.
