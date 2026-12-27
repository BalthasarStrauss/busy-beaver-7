(* BSIM7_5048.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5048) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=212780816447401 ops=31796024 p=12 *)
Lemma bsim_5048_00 : halts (TM_from_str "1RB0RD_0RC1RG_0RD1RF_1LD1LE_1RC0LE_1RE0RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31796040). vm_cast_no_check (eq_refl (Some true)). Qed.
