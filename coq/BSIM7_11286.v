(* BSIM7_11286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114574663380185 ops=46821721 p=8 *)
Lemma bsim_11286_00 : halts (TM_from_str "1RB1RC_0RC0LG_1LD0RG_1RE---_1RF1LE_1LE0LB_1RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46821737). vm_cast_no_check (eq_refl (Some true)). Qed.
