(* BSIM7_12805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34223570180157 ops=24479015 p=12 *)
Lemma bsim_12805_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LD1RE_1LB0LD_0RB1RG_1RB0LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479031). vm_cast_no_check (eq_refl (Some true)). Qed.
