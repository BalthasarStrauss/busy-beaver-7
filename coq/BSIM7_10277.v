(* BSIM7_10277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=178256394357263 ops=43894738 p=12 *)
Lemma bsim_10277_00 : halts (TM_from_str "1RB---_1RC1RB_1LD1RE_0RF0LE_0LD1RF_0LG1RA_1RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43894754). vm_cast_no_check (eq_refl (Some true)). Qed.
