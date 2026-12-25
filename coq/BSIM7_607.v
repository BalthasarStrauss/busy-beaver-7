(* BSIM7_607.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115555203437 ops=60585667 p=12 *)
Lemma bsim_607_00 : halts (TM_from_str "1RB0RF_1LC1LA_---1LD_0LE0LA_1RA1LD_1RG1RG_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60585683). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=195470797524 ops=61122394 p=12 *)
Lemma bsim_607_01 : halts (TM_from_str "1RB1RF_1RC0RD_1LD1LF_1RG1RE_0RA1LE_1RA0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61122410). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=204980750818 ops=61374667 p=12 *)
Lemma bsim_607_02 : halts (TM_from_str "1RB1LB_1RC0RD_1LA1LE_1RF1LC_1RG0LC_---0RA_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61374683). vm_cast_no_check (eq_refl (Some true)). Qed.
