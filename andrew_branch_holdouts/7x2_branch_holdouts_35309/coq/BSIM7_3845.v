(* BSIM7_3845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45608689346 ops=33706980 p=12 *)
Lemma bsim_3845_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC0LF_0RG0RA_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33706996). vm_cast_no_check (eq_refl (Some true)). Qed.
