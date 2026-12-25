(* BSIM7_908.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4142809010038 ops=20089781 p=12 *)
Lemma bsim_908_00 : halts (TM_from_str "1RB0LF_1RC0RA_0RD0RB_0RE0LF_1LF0RG_1LA0LD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20089797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=53556160644474 ops=20139668 p=12 *)
Lemma bsim_908_01 : halts (TM_from_str "1RB0RE_0RC1RG_1RD0LG_1LE0LB_0LF0LE_0RG1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20139684). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=132079086213731 ops=20147017 p=12 *)
Lemma bsim_908_02 : halts (TM_from_str "1RB0RF_1LC1RD_1LG0LD_1RE1LA_1RA1RD_1RD0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20147033). vm_cast_no_check (eq_refl (Some true)). Qed.
