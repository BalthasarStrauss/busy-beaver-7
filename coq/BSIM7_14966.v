(* BSIM7_14966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68224059885433 ops=23843862 p=8 *)
Lemma bsim_14966_00 : halts (TM_from_str "1RB1RC_1RC1RA_1LD1RE_1LB0LD_0RF1RE_1RB0RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23843878). vm_cast_no_check (eq_refl (Some true)). Qed.
