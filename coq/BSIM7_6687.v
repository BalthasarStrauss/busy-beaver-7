(* BSIM7_6687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39017582608 ops=23754011 p=12 *)
Lemma bsim_6687_00 : halts (TM_from_str "1RB0RB_1RC1LE_1LD1LE_0RF1LC_0LC1RA_---1RG_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23754027). vm_cast_no_check (eq_refl (Some true)). Qed.
