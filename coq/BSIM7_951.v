(* BSIM7_951.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 951) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20744253088933 ops=20962218 p=9 *)
Lemma bsim_951_00 : halts (TM_from_str "1RB0LB_1LC1LD_0RD1LB_1LA1RE_1RG0RF_0RA1RA_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20962234). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43186785368 ops=21075990 p=12 *)
Lemma bsim_951_01 : halts (TM_from_str "1RB1RE_0RC1RA_1LC0LD_1RB1LD_1RF0LF_---0RG_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43206412541 ops=21075990 p=12 *)
Lemma bsim_951_02 : halts (TM_from_str "1RB1RG_0RC1LE_1LC0LD_1RB1LD_1RF0RB_---1RA_1RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
