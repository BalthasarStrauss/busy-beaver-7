(* BSIM7_11040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1410467632089 ops=23372618 p=4 *)
Lemma bsim_11040_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0RA_1LE0LE_1RB0LD_1RB1RF_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23372634). vm_cast_no_check (eq_refl (Some true)). Qed.
