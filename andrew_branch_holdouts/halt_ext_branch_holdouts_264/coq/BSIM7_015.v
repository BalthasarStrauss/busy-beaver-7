(* BSIM7_015.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21856913526 ops=512802 p=4 *)
Lemma bsim_015_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RE_1RF0LG_1RB0LG_---1LA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 512818). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17025078691 ops=587945 p=8 *)
Lemma bsim_015_01 : halts (TM_from_str "1RB---_0LC0LC_1RE1LD_1LC0RA_0RF0LE_1LB0RG_1RE1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 587961). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17025078691 ops=587945 p=8 *)
Lemma bsim_015_02 : halts (TM_from_str "1RB---_0LC0LC_1RE1LD_1LC1RA_0RF0LE_1LB0RG_1RE1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 587961). vm_cast_no_check (eq_refl (Some true)). Qed.
