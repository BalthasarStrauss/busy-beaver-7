(* BSIM7_6506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=613026128739 ops=150468028 p=6 *)
Lemma bsim_6506_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA0RG_1RA1RC_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 150468044). vm_cast_no_check (eq_refl (Some true)). Qed.
