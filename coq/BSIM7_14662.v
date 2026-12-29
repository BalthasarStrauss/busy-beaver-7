(* BSIM7_14662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34785129098031 ops=20899250 p=12 *)
Lemma bsim_14662_00 : halts (TM_from_str "1RB0RG_0LC1RA_1LF0RD_1RE---_0RB1RC_1LA0LF_0LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20899266). vm_cast_no_check (eq_refl (Some true)). Qed.
