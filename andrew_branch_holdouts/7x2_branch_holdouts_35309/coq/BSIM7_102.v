(* BSIM7_102.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086722 ops=422689 p=12 *)
Lemma bsim_102_00 : halts (TM_from_str "1RB---_1RC0RB_1LD1RB_1LB1LE_0LF0LB_1LG0LB_1LD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 422705). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=8600036097 ops=426760 p=12 *)
Lemma bsim_102_01 : ~ halts (TM_from_str "1RB1LF_1RC0RF_1LD0RE_1RG0LC_0LF---_1LG1RA_1RF0RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 426776). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=14536738551 ops=433832 p=4 *)
Lemma bsim_102_02 : halts (TM_from_str "1RB0LG_1RC0LE_1RD0RF_1LE1RF_1RB1LB_1RA0LA_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.
