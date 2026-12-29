(* BSIM7_124.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 124) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086747 ops=447542 p=12 *)
Lemma bsim_124_00 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447558). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086750 ops=447542 p=12 *)
Lemma bsim_124_01 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447558). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086744 ops=447543 p=12 *)
Lemma bsim_124_02 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447559). vm_cast_no_check (eq_refl (Some true)). Qed.
