(* BSIM7_2840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53106869335 ops=24569307 p=12 *)
Lemma bsim_2840_00 : halts (TM_from_str "1RB0LC_1RC1RA_1LD1LA_1RG0LE_1RA0RF_1LC---_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24569323). vm_cast_no_check (eq_refl (Some true)). Qed.
