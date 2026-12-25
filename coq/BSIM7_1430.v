(* BSIM7_1430.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1430) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103579510471108 ops=23326054 p=12 *)
Lemma bsim_1430_00 : halts (TM_from_str "1RB---_1RC0RG_1RD0RF_1LE1RA_0RB0LF_0LG0LC_1RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23326070). vm_cast_no_check (eq_refl (Some true)). Qed.
