(* BSIM7_13383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101991685513234 ops=30529714 p=12 *)
Lemma bsim_13383_00 : halts (TM_from_str "1RB0LB_1LC1RE_0RE0LD_0LC1LF_0RA1RG_1RA1RC_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30529730). vm_cast_no_check (eq_refl (Some true)). Qed.
