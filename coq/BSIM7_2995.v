(* BSIM7_2995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50806251501 ops=28928921 p=12 *)
Lemma bsim_2995_00 : halts (TM_from_str "1RB0LE_0RC1RF_0RD1RC_1LE1RG_1LA1LG_---0RD_1LE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28928937). vm_cast_no_check (eq_refl (Some true)). Qed.
