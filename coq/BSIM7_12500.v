(* BSIM7_12500.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65240418506661 ops=29398507 p=12 *)
Lemma bsim_12500_00 : halts (TM_from_str "1RB0RD_1RC1RB_1LD0LC_1RG0LE_1LC1RF_0RE1RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29398523). vm_cast_no_check (eq_refl (Some true)). Qed.
