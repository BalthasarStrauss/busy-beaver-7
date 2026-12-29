(* BSIM7_12152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158329731025341 ops=29150218 p=12 *)
Lemma bsim_12152_00 : halts (TM_from_str "1RB0LC_0RC1RE_1LD1RC_0RB1LA_0RF0RD_1LC0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29150234). vm_cast_no_check (eq_refl (Some true)). Qed.
