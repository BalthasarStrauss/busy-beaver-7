(* BSIM7_411.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=512625634259 ops=48743248 p=12 *)
Lemma bsim_411_00 : halts (TM_from_str "1RB1RC_1LA0RG_0LE1LD_---1LC_0LF0RF_0LB0RA_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48743264). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128145437362987 ops=55164840 p=10 *)
Lemma bsim_411_01 : halts (TM_from_str "1RB0LD_1RC1LF_1LA1RE_1RE0LE_1RA0RF_1LC1RG_---0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 55164856). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=219966111294302 ops=56094165 p=7 *)
Lemma bsim_411_02 : halts (TM_from_str "1RB0RE_0RC1RG_1LD1RF_0LA0LD_1LC0LB_0RA1RF_---0LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 56094181). vm_cast_no_check (eq_refl (Some true)). Qed.
