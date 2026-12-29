(* BSIM7_347.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38136629192 ops=675101 p=12 *)
Lemma bsim_347_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF0RF_1LG0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31780754763 ops=675101 p=12 *)
Lemma bsim_347_01 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF0RG_0LB0LC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31780754765 ops=675101 p=12 *)
Lemma bsim_347_02 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF0RG_0LB0LC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.
