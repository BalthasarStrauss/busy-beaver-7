(* BSIM7_373.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=167770927782614 ops=43582308 p=12 *)
Lemma bsim_373_00 : halts (TM_from_str "1RB1LE_1LC0RE_1LB0LD_1LA1LD_0RB1LF_0RC1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43582324). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=188974572001 ops=80653701 p=12 *)
Lemma bsim_373_01 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RG_0RB1RE_---1LF_1LG0LF_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 80653717). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=560876799476 ops=91733182 p=12 *)
Lemma bsim_373_02 : halts (TM_from_str "1RB0RD_1LC1RA_---0LD_0LE1LD_1LF1LA_1RG0RB_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 91733198). vm_cast_no_check (eq_refl (Some true)). Qed.
