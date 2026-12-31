(* BSIM7_18760.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18760) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67085641862 ops=24809967 p=12 *)
Lemma bsim_18760_00 : halts (TM_from_str "1RB0LE_1LB1RC_0RD1LC_---1RA_1RA1RF_1RE1LG_0RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24809983). vm_cast_no_check (eq_refl (Some true)). Qed.
