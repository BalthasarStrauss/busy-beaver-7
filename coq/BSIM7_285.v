(* BSIM7_285.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 285) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53344293471769 ops=51297405 p=10 *)
Lemma bsim_285_00 : halts (TM_from_str "1RB0RD_1RC1RF_0LD---_0RF0LE_1LD1LE_1RG1RA_1RB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 51297421). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=391784640046 ops=77503194 p=12 *)
Lemma bsim_285_01 : halts (TM_from_str "1RB1RE_1LC0RE_0RD1LC_1LE0LD_1RA1LF_0RG0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77503210). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=85616500004 ops=83765905 p=4 *)
Lemma bsim_285_02 : halts (TM_from_str "1RB0LE_0LC1RD_1LG1LA_1RA1RG_---1LF_0LA1LC_0RB0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 83765921). vm_cast_no_check (eq_refl (Some true)). Qed.
