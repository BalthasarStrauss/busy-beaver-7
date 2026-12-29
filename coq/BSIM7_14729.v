(* BSIM7_14729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57983558956 ops=25795602 p=12 *)
Lemma bsim_14729_00 : halts (TM_from_str "1RB0LB_1RC1LB_1LD0RE_0LF1LA_0LD1RF_0RA1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25795618). vm_cast_no_check (eq_refl (Some true)). Qed.
