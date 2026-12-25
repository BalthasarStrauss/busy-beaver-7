(* BSIM7_860.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760756347344 ops=20760785 p=12 *)
Lemma bsim_860_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD1RC_0RE1RF_0LF1RE_1LB0RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20018218318587 ops=20924987 p=12 *)
Lemma bsim_860_01 : halts (TM_from_str "1RB1LD_1RC0RA_1RD1LE_0LA1LD_---0RF_1LA0RG_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20925003). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43339993152 ops=21056886 p=12 *)
Lemma bsim_860_02 : halts (TM_from_str "1RB1LC_0RC0RD_1LD0LF_1LA0LE_0RB0LG_1RB1LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21056902). vm_cast_no_check (eq_refl (Some true)). Qed.
