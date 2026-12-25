(* BSIM7_190.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 190) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427203082458 ops=48743248 p=12 *)
Lemma bsim_190_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE---_0LF1LC_0LB1LG_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140535937392 ops=54133032 p=12 *)
Lemma bsim_190_01 : halts (TM_from_str "1RB0RC_0LA0LD_1LD0RF_0LE1RA_1LF1LE_1RG1RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54133048). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128112918936071 ops=71767578 p=12 *)
Lemma bsim_190_02 : halts (TM_from_str "1RB---_0LC1RF_0RA1RD_1RE0RG_1LF1LE_1RC0LE_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71767594). vm_cast_no_check (eq_refl (Some true)). Qed.
