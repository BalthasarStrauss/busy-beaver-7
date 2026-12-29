(* BSIM7_13100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113117925186052 ops=38676616 p=12 *)
Lemma bsim_13100_00 : halts (TM_from_str "1RB0RC_1RC1RG_1LD0RF_1LE1RA_1RB0LC_0RD1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38676632). vm_cast_no_check (eq_refl (Some true)). Qed.
