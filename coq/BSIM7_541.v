(* BSIM7_541.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 541) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65128419870 ops=30074116 p=12 *)
Lemma bsim_541_00 : halts (TM_from_str "1RB1LE_1RC1RA_0LD1RF_1RA1LD_0LA0RA_0RG1RB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30074132). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36580345633 ops=30258564 p=12 *)
Lemma bsim_541_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LA0LB_0RB0RC_1LF0LB_---1LG_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30258580). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74401461541 ops=30300439 p=12 *)
Lemma bsim_541_02 : halts (TM_from_str "1RB1RA_1LC1RD_1LE1LD_1RE0RB_1RA1LF_0LG1LC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30300455). vm_cast_no_check (eq_refl (Some true)). Qed.
