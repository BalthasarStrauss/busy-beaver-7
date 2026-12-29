(* BSIM7_967.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 967) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28180150995 ops=1890813 p=12 *)
Lemma bsim_967_00 : halts (TM_from_str "1RB0RB_1LC1RG_0RD0LB_1LE1RC_1RF---_1LB0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28180150993 ops=1890813 p=12 *)
Lemma bsim_967_01 : halts (TM_from_str "1RB0RB_1LC1RG_0RD0LB_1LE1RC_1RF---_1LE0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890829). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28180150994 ops=1890813 p=12 *)
Lemma bsim_967_02 : halts (TM_from_str "1RB0RB_1LC1RG_0RD0LB_1LE1RC_1RF---_1LG0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1890829). vm_cast_no_check (eq_refl (Some true)). Qed.
