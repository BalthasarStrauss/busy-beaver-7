(* BSIM7_296.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 296) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2118871739727 ops=20969825 p=12 *)
Lemma bsim_296_00 : halts (TM_from_str "1RB0RC_1LC1RG_1RA0LD_1LC0LE_1LF0LC_0LG1LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20969841). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64745839934 ops=21075990 p=12 *)
Lemma bsim_296_01 : halts (TM_from_str "1RB1LA_1LC1RF_1LA1RD_0RG0RE_1LE0LA_1RB0RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68630573468674 ops=23515257 p=9 *)
Lemma bsim_296_02 : halts (TM_from_str "1RB0RE_1LC1LB_1RA0LD_0LB1RD_0RF1RA_1RA1RG_---1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23515273). vm_cast_no_check (eq_refl (Some true)). Qed.
