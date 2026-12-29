(* BSIM7_004.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16194522043 ops=340827 p=12 *)
Lemma bsim_004_00 : halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1LE1RA_1RF1RB_1RG1RF_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 340843). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16151883970 ops=433832 p=4 *)
Lemma bsim_004_01 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RE_0RF0LG_0LG0LD_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16151883970 ops=433832 p=4 *)
Lemma bsim_004_02 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0RE_1LA1RE_0RF1LG_0LG0LD_1RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 433848). vm_cast_no_check (eq_refl (Some true)). Qed.
