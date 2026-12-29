(* BSIM7_194.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 194) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11721703908 ops=487070 p=8 *)
Lemma bsim_194_00 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1LB0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703906 ops=487070 p=8 *)
Lemma bsim_194_01 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1LC0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703894 ops=487070 p=8 *)
Lemma bsim_194_02 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1LE0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.
