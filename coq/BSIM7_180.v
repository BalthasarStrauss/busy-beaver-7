(* BSIM7_180.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 180) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15508418291184 ops=39939175 p=12 *)
Lemma bsim_180_00 : halts (TM_from_str "1RB1LE_1LC0RA_1RG1LD_1LE0LB_1RB0LF_1LD0LA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39939191). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=359625828832474 ops=40347514 p=12 *)
Lemma bsim_180_01 : halts (TM_from_str "1RB0LE_0RC0LF_1RD0RB_0LE0RG_1LA1LE_1LF1RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40347530). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=113598161219 ops=42564315 p=12 *)
Lemma bsim_180_02 : halts (TM_from_str "1RB1RF_0RC1LD_0LD1RE_1LB1LC_0RA0RD_1RA1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42564331). vm_cast_no_check (eq_refl (Some true)). Qed.
