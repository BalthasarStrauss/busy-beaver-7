(* BSIM7_17033.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17033) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53296955151842 ops=23566675 p=12 *)
Lemma bsim_17033_00 : halts (TM_from_str "1RB1RC_1LB1LA_0RD0RA_1LD1RE_0RG0LF_0LE1LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23566691). vm_cast_no_check (eq_refl (Some true)). Qed.
