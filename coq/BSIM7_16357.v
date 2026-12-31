(* BSIM7_16357.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26789799450 ops=21550906 p=8 *)
Lemma bsim_16357_00 : halts (TM_from_str "1RB1RD_1RC0RG_1LD---_0RA0LE_0LF0LF_1LD1RB_0RF1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21550922). vm_cast_no_check (eq_refl (Some true)). Qed.
