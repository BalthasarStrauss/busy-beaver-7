(* BSIM7_2710.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2710) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52605574837 ops=25633510 p=12 *)
Lemma bsim_2710_00 : halts (TM_from_str "1RB1LA_0RC1RE_1RD1LF_1RE0RA_0RF1RC_0LG0LC_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633526). vm_cast_no_check (eq_refl (Some true)). Qed.
