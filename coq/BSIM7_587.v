(* BSIM7_587.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 587) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180622487462 ops=54078665 p=12 *)
Lemma bsim_587_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LA1RE_0LA0LB_1RG1LD_0RB0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54078681). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=442424581477 ops=54084374 p=12 *)
Lemma bsim_587_01 : halts (TM_from_str "1RB1RC_0RC0RE_0RD1RF_1LA1LG_1RF---_1LG0RA_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54084390). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59786779342 ops=54137360 p=12 *)
Lemma bsim_587_02 : halts (TM_from_str "1RB1LF_1LC1RF_1LD1RC_0LC0LE_1RA1LE_1RG0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
