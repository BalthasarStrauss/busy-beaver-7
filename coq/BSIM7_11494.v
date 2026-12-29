(* BSIM7_11494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64745839934 ops=21075990 p=12 *)
Lemma bsim_11494_00 : halts (TM_from_str "1RB1RC_1LA1RF_1RG0RD_1LD0LE_1RB1LE_1RB0RC_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
