(* BSIM7_3995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923254428834 ops=33065193 p=12 *)
Lemma bsim_3995_00 : halts (TM_from_str "1RB1LG_1RC1RF_1LD0RA_---1LE_1LF1LE_0LA0LC_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
