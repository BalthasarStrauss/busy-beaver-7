(* BSIM7_17708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745839934 ops=21075990 p=12 *)
Lemma bsim_17708_00 : halts (TM_from_str "1RB0RF_0LC1RA_0RD1RC_1LD0LE_1RB1LE_1RG0RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
