(* BSIM7_6659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14906970677 ops=175808497 p=10 *)
Lemma bsim_6659_00 : halts (TM_from_str "1RB0RG_1LC0RG_1LD0LC_1RE0LF_0RA1RD_---1LC_0RC1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 175808513). vm_cast_no_check (eq_refl (Some true)). Qed.
