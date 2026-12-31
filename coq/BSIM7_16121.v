(* BSIM7_16121.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031470 ops=20306528 p=12 *)
Lemma bsim_16121_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RF_1LF1LF_1RA0RG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
