(* BSIM7_11487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790840046999 ops=20306528 p=12 *)
Lemma bsim_11487_00 : halts (TM_from_str "1RB1RA_0RC0LG_0LD1RC_1LE0RF_1RF0LE_1RA---_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
