(* BSIM7_315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=303314271131 ops=72119035 p=12 *)
Lemma bsim_315_00 : halts (TM_from_str "1RB0LF_1LC0RF_1RD1LC_1RA0LE_0RF1LD_0RG1RC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72119051). vm_cast_no_check (eq_refl (Some true)). Qed.
