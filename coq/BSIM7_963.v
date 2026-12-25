(* BSIM7_963.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11268610970093 ops=24407321 p=12 *)
Lemma bsim_963_00 : halts (TM_from_str "1RB1RG_1RC1RE_1LD0RE_0LE0LD_0RF1LD_1RA1LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24407337). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=53783511157724 ops=24417751 p=10 *)
Lemma bsim_963_01 : halts (TM_from_str "1RB---_1RC1LD_1RD0RC_1LE1LG_0LF0RB_1LB0LC_0RB0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24417767). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7937584826613 ops=24450106 p=12 *)
Lemma bsim_963_02 : halts (TM_from_str "1RB1RC_1LC0RA_1RF0LD_0LE0LD_0LB0RG_1RE1RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24450122). vm_cast_no_check (eq_refl (Some true)). Qed.
