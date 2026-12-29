(* BSIM7_641.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996236 ops=1507562 p=12 *)
Lemma bsim_641_00 : halts (TM_from_str "1RB0LC_0RC1RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117336 ops=1507562 p=12 *)
Lemma bsim_641_01 : halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117326 ops=1507562 p=12 *)
Lemma bsim_641_02 : halts (TM_from_str "1RB0LE_0LC0RG_1LF1RD_0RE0RA_1RC0LA_1LD0LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
