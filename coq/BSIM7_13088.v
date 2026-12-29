(* BSIM7_13088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127282190367234 ops=36079386 p=7 *)
Lemma bsim_13088_00 : halts (TM_from_str "1RB0RF_1LC1RD_0LD0LC_1LE0RB_1LF1LG_1RA1LF_---1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 36079402). vm_cast_no_check (eq_refl (Some true)). Qed.
