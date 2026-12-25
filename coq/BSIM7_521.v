(* BSIM7_521.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36130212045 ops=26164534 p=12 *)
Lemma bsim_521_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RE1RF_1RF1LA_0RG0LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36130216127 ops=26164534 p=12 *)
Lemma bsim_521_01 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RE1RF_1RF1LA_0RG1RE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72240739161 ops=26166416 p=12 *)
Lemma bsim_521_02 : halts (TM_from_str "1RB0LE_1RC1LC_1LD0RF_0RE1LD_0RB1LA_1RG1LF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
