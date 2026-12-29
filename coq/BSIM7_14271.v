(* BSIM7_14271.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51793310822581 ops=24732342 p=12 *)
Lemma bsim_14271_00 : halts (TM_from_str "1RB0RG_1RC1RF_1LD1RE_1LB0LD_0RA0LD_1RD1RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24732358). vm_cast_no_check (eq_refl (Some true)). Qed.
