(* BSIM7_412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23680554728232 ops=85355344 p=3 *)
Lemma bsim_412_00 : halts (TM_from_str "1RB1LG_0LC0RG_1LF0RD_1RE---_1RC1RC_0RB0LF_1RA0LG") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 85355360). vm_cast_no_check (eq_refl (Some true)). Qed.
