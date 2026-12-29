(* BSIM7_4678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123305215655 ops=55392462 p=12 *)
Lemma bsim_4678_00 : halts (TM_from_str "1RB1RF_0RC0RF_1LD1RC_0LE---_1RF1LE_1RA0LG_0RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55392478). vm_cast_no_check (eq_refl (Some true)). Qed.
