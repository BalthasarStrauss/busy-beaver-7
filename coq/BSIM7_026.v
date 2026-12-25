(* BSIM7_026.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 26) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130132846385499 ops=31431120 p=10 *)
Lemma bsim_026_00 : halts (TM_from_str "1RB0LA_1LC0RD_1LA1RD_1RF1RE_0RB0LA_0LG1RG_---1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70369176200652 ops=31633465 p=10 *)
Lemma bsim_026_01 : halts (TM_from_str "1RB1RD_1LC1RG_1RE0LD_1LC0LG_1RG1RF_1RC---_0RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31633481). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50009389234549 ops=31682850 p=10 *)
Lemma bsim_026_02 : halts (TM_from_str "1RB1LF_1RC0RD_0LD0RF_0RG1RE_1LA1RB_1LA0LA_---1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31682866). vm_cast_no_check (eq_refl (Some true)). Qed.
