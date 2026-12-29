(* BSIM7_11715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72215485119233 ops=23089357 p=8 *)
Lemma bsim_11715_00 : halts (TM_from_str "1RB0LD_1RC0LB_1LD1RE_0RB0LA_0RC0RF_1RD1RG_1RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23089373). vm_cast_no_check (eq_refl (Some true)). Qed.
