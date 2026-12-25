(* BSIM7_525.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 525) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72240714363 ops=26166416 p=12 *)
Lemma bsim_525_00 : halts (TM_from_str "1RB0LF_1RC1LG_1LC1LD_1RE1LD_---1RA_0RG1LA_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72240722629 ops=26166416 p=12 *)
Lemma bsim_525_01 : halts (TM_from_str "1RB0LF_1RC1LG_1LC1RD_1RE1LD_---1RA_0RG1LA_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90299269076 ops=26166416 p=12 *)
Lemma bsim_525_02 : halts (TM_from_str "1RB0LF_1RC1LG_1LD0RG_1RE1LD_---1RA_0RB1LA_0RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
