(* BSIM7_16930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36607831473 ops=23227616 p=12 *)
Lemma bsim_16930_00 : halts (TM_from_str "1RB1RC_1LA---_1LF0RD_1RE1LG_0RC1LA_0LA0LE_0LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.
