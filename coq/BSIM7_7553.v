(* BSIM7_7553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38026410846583 ops=24311466 p=12 *)
Lemma bsim_7553_00 : halts (TM_from_str "1RB0RF_1RC0LE_0RD0RG_1LE---_0LA1LE_0LG0RG_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24311482). vm_cast_no_check (eq_refl (Some true)). Qed.
