(* BSIM7_231.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11153009473 ops=491092 p=12 *)
Lemma bsim_231_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491108). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18676334331 ops=491802 p=12 *)
Lemma bsim_231_01 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA1RE_1LB0RF_0RG---_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 491818). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387821909 ops=497318 p=12 *)
Lemma bsim_231_02 : halts (TM_from_str "1RB---_0RC0LA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_1RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 497334). vm_cast_no_check (eq_refl (Some true)). Qed.
