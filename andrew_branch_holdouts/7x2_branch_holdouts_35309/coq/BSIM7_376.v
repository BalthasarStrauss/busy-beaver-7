(* BSIM7_376.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44490393151 ops=693282 p=12 *)
Lemma bsim_376_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1LE1RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135028161 ops=693282 p=12 *)
Lemma bsim_376_01 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1RA1RD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10149297857 ops=694319 p=6 *)
Lemma bsim_376_02 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LG1LE_1LF0RG_1LC0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 694335). vm_cast_no_check (eq_refl (Some true)). Qed.
