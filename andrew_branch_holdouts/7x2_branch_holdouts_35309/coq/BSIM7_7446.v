(* BSIM7_7446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10662914790 ops=332503927 p=12 *)
Lemma bsim_7446_00 : halts (TM_from_str "1RB0RB_1LC0LE_0RD0LB_0RA1RD_0LB0LF_1LC0LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 332503943). vm_cast_no_check (eq_refl (Some true)). Qed.
