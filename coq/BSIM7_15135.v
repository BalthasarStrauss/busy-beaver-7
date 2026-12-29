(* BSIM7_15135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776608469252 ops=23407361 p=12 *)
Lemma bsim_15135_00 : halts (TM_from_str "1RB1RG_1RC1LE_1RD1RA_1RE---_0LF1LB_0RB0LE_1LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23407377). vm_cast_no_check (eq_refl (Some true)). Qed.
