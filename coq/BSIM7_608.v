(* BSIM7_608.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=204950011698 ops=61374667 p=12 *)
Lemma bsim_608_00 : halts (TM_from_str "1RB1LB_1RC1LA_1LD1LE_1RF0RB_1RG0LC_---0RD_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61374683). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=205192797358 ops=61508507 p=12 *)
Lemma bsim_608_01 : halts (TM_from_str "1RB0RE_1RC0RA_1LD1LG_0LF0RE_---1LC_1RA1RG_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61508523). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=196946972823 ops=61667225 p=12 *)
Lemma bsim_608_02 : halts (TM_from_str "1RB0LE_1RC1LB_0RD1RG_1RE1RF_1LA1LF_1LE0RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61667241). vm_cast_no_check (eq_refl (Some true)). Qed.
