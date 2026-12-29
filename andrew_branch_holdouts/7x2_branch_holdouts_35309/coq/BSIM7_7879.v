(* BSIM7_7879.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7879) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5555017355682 ops=652029418 p=6 *)
Lemma bsim_7879_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RC_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 652029434). vm_cast_no_check (eq_refl (Some true)). Qed.
