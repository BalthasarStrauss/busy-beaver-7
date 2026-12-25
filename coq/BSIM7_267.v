(* BSIM7_267.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23186468987300 ops=36857515 p=12 *)
Lemma bsim_267_00 : halts (TM_from_str "1RB0LF_1RC0LB_0RD1RF_1RE0RB_1LA0RA_1RG1RD_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36857531). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1205386763344 ops=44992415 p=12 *)
Lemma bsim_267_01 : halts (TM_from_str "1RB0LA_0RC1LE_1RD1RF_1LB0RB_0LA1RG_0RE0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44992431). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=435694987487202 ops=53975081 p=12 *)
Lemma bsim_267_02 : halts (TM_from_str "1RB0RA_1RC0RA_0LD1LC_1LF0RE_1LB---_1LG0LB_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53975097). vm_cast_no_check (eq_refl (Some true)). Qed.
