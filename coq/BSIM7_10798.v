(* BSIM7_10798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64779192468 ops=45315844 p=12 *)
Lemma bsim_10798_00 : halts (TM_from_str "1RB1RC_0RC0LD_1RD0LG_1LE1LB_1RF0LB_0RA0RB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45315860). vm_cast_no_check (eq_refl (Some true)). Qed.
