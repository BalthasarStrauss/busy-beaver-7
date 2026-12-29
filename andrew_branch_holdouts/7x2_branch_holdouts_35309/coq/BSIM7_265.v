(* BSIM7_265.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 265) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931702 ops=535573 p=8 *)
Lemma bsim_265_00 : halts (TM_from_str "1RB0LG_1LC1RA_0LD0RC_1RE0LF_0RB0RG_1LC1LD_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20427592979 ops=535573 p=8 *)
Lemma bsim_265_01 : halts (TM_from_str "1RB0RF_1LC1RA_0LD0RC_1RE0LF_0RB0LC_0RG1LD_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20427408207 ops=535573 p=8 *)
Lemma bsim_265_02 : halts (TM_from_str "1RB0RF_1LC1RA_0LD0RC_1RE0LF_0RB0RB_0RG1LD_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.
