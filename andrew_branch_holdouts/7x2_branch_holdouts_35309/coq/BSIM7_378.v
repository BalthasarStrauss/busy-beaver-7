(* BSIM7_378.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54782827541 ops=697449 p=12 *)
Lemma bsim_378_00 : halts (TM_from_str "1RB1LD_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC0RB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 697465). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54782827541 ops=697449 p=12 *)
Lemma bsim_378_01 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC0RB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 697465). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44491921433 ops=699082 p=9 *)
Lemma bsim_378_02 : halts (TM_from_str "1RB1LF_0LC0LG_0RE1LD_1LE1RF_1RC0LA_1LB0RF_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 699098). vm_cast_no_check (eq_refl (Some true)). Qed.
