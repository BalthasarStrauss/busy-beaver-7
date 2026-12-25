(* BSIM7_566.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83769619223 ops=48018730 p=12 *)
Lemma bsim_566_00 : halts (TM_from_str "1RB0RB_1LC0LG_1LD1RC_1LF0RE_1LG1RD_---1RB_0LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83724194399 ops=48018730 p=12 *)
Lemma bsim_566_01 : halts (TM_from_str "1RB1LC_0LC1RF_0LG0RD_1LE1RC_1LA1LD_1LC1RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018746). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83724199969 ops=48018730 p=12 *)
Lemma bsim_566_02 : halts (TM_from_str "1RB1LC_0LC1RF_0LG0RD_1LE1RC_1LA1LD_1LG1RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018746). vm_cast_no_check (eq_refl (Some true)). Qed.
