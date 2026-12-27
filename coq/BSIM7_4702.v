(* BSIM7_4702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52633323524 ops=31002279 p=12 *)
Lemma bsim_4702_00 : halts (TM_from_str "1RB0RF_1RC1RD_1LD1LE_0RE1LC_0LC1RA_1RG1RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002295). vm_cast_no_check (eq_refl (Some true)). Qed.
