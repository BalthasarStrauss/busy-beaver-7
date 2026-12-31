(* BSIM7_17254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23648601263296 ops=24134337 p=12 *)
Lemma bsim_17254_00 : halts (TM_from_str "1RB---_1RC0LE_1LD0LC_1RB0LC_1LD1RF_0RG0RA_1RE1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
