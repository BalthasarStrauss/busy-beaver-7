(* BSIM7_10806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=128512335849068 ops=45381143 p=12 *)
Lemma bsim_10806_00 : halts (TM_from_str "1RB---_0RC0RG_1RD0LF_1RE0RC_1LC0RA_1LC1LB_0RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45381159). vm_cast_no_check (eq_refl (Some true)). Qed.
