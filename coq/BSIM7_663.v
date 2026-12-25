(* BSIM7_663.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 663) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26823642212846 ops=32188423 p=12 *)
Lemma bsim_663_00 : halts (TM_from_str "1RB1LA_0RC1RG_1RD1LD_1RE0LD_1LC0RF_---1RA_1LC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32188439). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117367284576157 ops=32362597 p=12 *)
Lemma bsim_663_01 : halts (TM_from_str "1RB1RC_0LC0LB_---0LD_1LE1LD_1RF0LG_1RA1RE_0LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32362613). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51077286832390 ops=32422526 p=12 *)
Lemma bsim_663_02 : halts (TM_from_str "1RB1LF_0RC1RF_1LD0RF_1LE1LC_0RA1LD_1RG0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32422542). vm_cast_no_check (eq_refl (Some true)). Qed.
