(* BSIM7_9456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158122145611211 ops=42485410 p=10 *)
Lemma bsim_9456_00 : halts (TM_from_str "1RB0LG_1RC1RF_1LD0RF_1LA0LE_1LC1LC_1RE1RB_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42485426). vm_cast_no_check (eq_refl (Some true)). Qed.
