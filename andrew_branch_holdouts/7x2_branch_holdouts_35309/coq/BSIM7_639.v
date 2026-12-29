(* BSIM7_639.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 639) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125023532 ops=1507562 p=12 *)
Lemma bsim_639_00 : halts (TM_from_str "1RB---_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0RB0LF_0LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996244 ops=1507562 p=12 *)
Lemma bsim_639_01 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996238 ops=1507562 p=12 *)
Lemma bsim_639_02 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
