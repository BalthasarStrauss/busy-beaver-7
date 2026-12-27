(* BSIM7_11217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98344499163019 ops=46580531 p=12 *)
Lemma bsim_11217_00 : halts (TM_from_str "1RB1LC_1LC0RC_1RD0LC_1RE---_0RF1RA_0LB0RG_1RE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46580547). vm_cast_no_check (eq_refl (Some true)). Qed.
