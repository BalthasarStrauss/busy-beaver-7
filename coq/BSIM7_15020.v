(* BSIM7_15020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28395629324 ops=20592668 p=12 *)
Lemma bsim_15020_00 : halts (TM_from_str "1RB0LG_0RC0RC_0RD0RF_1LE0LE_1LA0LC_1LD1RF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20592684). vm_cast_no_check (eq_refl (Some true)). Qed.
