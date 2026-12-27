(* BSIM7_9653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8050842806643 ops=29232368 p=12 *)
Lemma bsim_9653_00 : halts (TM_from_str "1RB0LA_0LC1RD_1RE1LA_0RE---_1RF0RC_1LA0RG_0RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29232384). vm_cast_no_check (eq_refl (Some true)). Qed.
