(* BSIM7_195.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11721703897 ops=487070 p=8 *)
Lemma bsim_195_00 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1LG0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703894 ops=487070 p=8 *)
Lemma bsim_195_01 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1RE0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703897 ops=487070 p=8 *)
Lemma bsim_195_02 : halts (TM_from_str "1RB0LG_0LB1RC_0LD1RE_1LA1LD_1RF0RE_0RB---_1RG0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.
