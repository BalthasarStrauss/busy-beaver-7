(* BSIM7_861.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43186788384 ops=21075990 p=12 *)
Lemma bsim_861_00 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_1RF0LG_---0LG_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43176985088 ops=21075990 p=12 *)
Lemma bsim_861_01 : halts (TM_from_str "1RB1LA_0RC1RD_1LC0LA_1RB0RE_1RF0RG_---0LA_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43245759371 ops=21108471 p=12 *)
Lemma bsim_861_02 : halts (TM_from_str "1RB1RF_1LB0LC_1RD1LC_0RB1RE_0RA0RA_0RG0RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108487). vm_cast_no_check (eq_refl (Some true)). Qed.
