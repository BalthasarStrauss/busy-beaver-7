(* BSIM7_4472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21337066827660 ops=30950384 p=12 *)
Lemma bsim_4472_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD1RF_0RB1LE_0LC0LE_1RA0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30950400). vm_cast_no_check (eq_refl (Some true)). Qed.
