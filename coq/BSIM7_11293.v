(* BSIM7_11293.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11293) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=161253204641841 ops=46821721 p=8 *)
Lemma bsim_11293_00 : halts (TM_from_str "1RB1RC_0RC1LE_0LD0RG_0RE---_1LF0LF_0RB0LG_1RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
