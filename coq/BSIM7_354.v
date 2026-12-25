(* BSIM7_354.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22422138951857 ops=27770891 p=12 *)
Lemma bsim_354_00 : halts (TM_from_str "1RB1RE_1RC0RA_0LD---_1RB0LE_1RD1LF_1LA1LG_0LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27770907). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=158122145611283 ops=41032903 p=10 *)
Lemma bsim_354_01 : halts (TM_from_str "1RB0RG_1LC1LE_1RD1RD_1RF0LB_1LD1LB_1RA0RC_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41032919). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=268628795066535 ops=54608355 p=6 *)
Lemma bsim_354_02 : halts (TM_from_str "1RB0LB_0RC0RB_1LD1RE_0LA0LG_1LF0RE_0LD0RC_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 54608371). vm_cast_no_check (eq_refl (Some true)). Qed.
