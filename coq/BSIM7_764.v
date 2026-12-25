(* BSIM7_764.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 764) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=305176960111993 ops=38988290 p=12 *)
Lemma bsim_764_00 : halts (TM_from_str "1RB0LA_1RC1RG_1RD1RC_0RE1RF_0LF0RB_1LA1RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38988306). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=81014485149 ops=39022675 p=12 *)
Lemma bsim_764_01 : halts (TM_from_str "1RB1RD_0LC1RE_1LD1LB_1RA0LG_---0RF_1RC1LB_0LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39022691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=81053503421 ops=39022675 p=12 *)
Lemma bsim_764_02 : halts (TM_from_str "1RB1RD_0LC1RE_1LD1LB_1RA0LG_---0RF_1RC1LG_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39022691). vm_cast_no_check (eq_refl (Some true)). Qed.
