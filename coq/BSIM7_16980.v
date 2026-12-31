(* BSIM7_16980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25975826499351 ops=20872420 p=12 *)
Lemma bsim_16980_00 : halts (TM_from_str "1RB1LB_1RC---_0RD1RC_1LE1RF_1LF1LE_0RA0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20872436). vm_cast_no_check (eq_refl (Some true)). Qed.
