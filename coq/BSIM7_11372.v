(* BSIM7_11372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75005398047610 ops=47098361 p=12 *)
Lemma bsim_11372_00 : halts (TM_from_str "1RB0LC_1LC0RG_1RE0LD_1LC0LD_1RF0RC_0RA1RC_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47098377). vm_cast_no_check (eq_refl (Some true)). Qed.
