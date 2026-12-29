(* BSIM7_642.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 642) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904117324 ops=1507562 p=12 *)
Lemma bsim_642_00 : halts (TM_from_str "1RB0LE_0LC1RC_---1RD_0RE0RA_1RF0LA_1LG1RD_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117330 ops=1507562 p=12 *)
Lemma bsim_642_01 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117326 ops=1507562 p=12 *)
Lemma bsim_642_02 : halts (TM_from_str "1RB0LE_0LC1RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
