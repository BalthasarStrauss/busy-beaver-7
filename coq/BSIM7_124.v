(* BSIM7_124.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38653892004351 ops=59224781 p=12 *)
Lemma bsim_124_00 : halts (TM_from_str "1RB0LF_0RC1RG_1LD0RG_0LD0LE_1RF---_1LA1LF_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59224797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97355430065 ops=66489195 p=12 *)
Lemma bsim_124_01 : halts (TM_from_str "1RB0RA_1LC0RA_1RG1LD_0LE---_0LF1LF_0LB1RF_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66489211). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=266873868561380 ops=70462699 p=12 *)
Lemma bsim_124_02 : halts (TM_from_str "1RB1RG_0RC0RB_1LD1RB_1LE1LG_0LA0RF_0LB1LD_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70462715). vm_cast_no_check (eq_refl (Some true)). Qed.
