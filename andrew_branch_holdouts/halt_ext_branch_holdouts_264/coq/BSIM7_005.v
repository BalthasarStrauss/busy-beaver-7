(* BSIM7_005.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16151883971 ops=433832 p=4 *)
Lemma bsim_005_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RE_0RF1RF_0LG0LD_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14536738546 ops=433832 p=4 *)
Lemma bsim_005_01 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RE_1RF0RG_1RB0LG_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14536738546 ops=433832 p=4 *)
Lemma bsim_005_02 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RE_1RF1RG_1RB0LG_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.
