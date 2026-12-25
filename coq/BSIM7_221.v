(* BSIM7_221.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 221) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66528245411 ops=21659211 p=12 *)
Lemma bsim_221_00 : halts (TM_from_str "1RB1LG_0LC1RA_---1LD_0LE1RE_0RA1LF_1LC0LA_0RD1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21659227). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=107557969396388 ops=34342108 p=7 *)
Lemma bsim_221_01 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RG_0RE0RC_1RB---_0RC1RE_0LF0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29686955504525 ops=62910930 p=12 *)
Lemma bsim_221_02 : halts (TM_from_str "1RB0RD_0RC0RC_1LD0RF_0LE0LD_1RE1LC_1RG1LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62910946). vm_cast_no_check (eq_refl (Some true)). Qed.
