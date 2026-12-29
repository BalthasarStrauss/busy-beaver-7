(* BSIM7_7454.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7454) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10662914752 ops=332503927 p=12 *)
Lemma bsim_7454_00 : halts (TM_from_str "1RB0RB_1LC0LE_0RD0LB_0RA1RD_0LF0LF_1LC1LG_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 332503943). vm_cast_no_check (eq_refl (Some true)). Qed.
