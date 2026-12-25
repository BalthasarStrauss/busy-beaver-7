(* BSIM7_142.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48123875605 ops=31504679 p=12 *)
Lemma bsim_142_00 : halts (TM_from_str "1RB0LB_1LC1LB_0RD1RC_1LE1RF_0LA1RC_1RG0RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31504695). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=147279530762435 ops=31670283 p=12 *)
Lemma bsim_142_01 : halts (TM_from_str "1RB---_1LC1RG_1RF1RD_0LD1LE_1LC0LE_1RA0RC_0RB0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31670299). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=452312576793610 ops=55234683 p=10 *)
Lemma bsim_142_02 : halts (TM_from_str "1RB1LF_0LC0RE_1RD0LD_1LA1LD_0RC0RG_0LA---_1LA1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 55234699). vm_cast_no_check (eq_refl (Some true)). Qed.
