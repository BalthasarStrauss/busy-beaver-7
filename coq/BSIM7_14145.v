(* BSIM7_14145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42649854637 ops=21807435 p=12 *)
Lemma bsim_14145_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_0LE1LC_1RB1LE_1RG0RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21807451). vm_cast_no_check (eq_refl (Some true)). Qed.
