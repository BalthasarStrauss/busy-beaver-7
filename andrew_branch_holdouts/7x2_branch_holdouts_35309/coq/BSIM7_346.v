(* BSIM7_346.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31780245359 ops=675101 p=12 *)
Lemma bsim_346_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF0RG_0LC1RB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31780245357 ops=675101 p=12 *)
Lemma bsim_346_01 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_0RF1RG_0LC1RB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31780754764 ops=675101 p=12 *)
Lemma bsim_346_02 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF0RF_0LG0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.
