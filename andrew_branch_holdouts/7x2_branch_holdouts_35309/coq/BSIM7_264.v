(* BSIM7_264.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931702 ops=535573 p=8 *)
Lemma bsim_264_00 : halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0RB_1LC1LD_------") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931702 ops=535573 p=8 *)
Lemma bsim_264_01 : halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0RF_1LC1LD_------") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17023024088 ops=535573 p=8 *)
Lemma bsim_264_02 : halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0RG_1LC1LD_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.
