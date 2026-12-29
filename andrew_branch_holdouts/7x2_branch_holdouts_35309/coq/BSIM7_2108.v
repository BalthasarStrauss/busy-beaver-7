(* BSIM7_2108.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2108) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6379685428572 ops=8652722 p=8 *)
Lemma bsim_2108_00 : halts (TM_from_str "1RB---_1LC0RF_0LD1LB_1RE0LA_1RB0RC_1RG0LB_1RE0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 8652738). vm_cast_no_check (eq_refl (Some true)). Qed.
