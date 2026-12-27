(* BSIM7_8866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162930959437 ops=40843167 p=12 *)
Lemma bsim_8866_00 : halts (TM_from_str "1RB0RG_1LC1RF_---1LD_1LE1LC_1RF1LA_0RA1RA_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40843183). vm_cast_no_check (eq_refl (Some true)). Qed.
