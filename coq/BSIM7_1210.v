(* BSIM7_1210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19901634115849 ops=21628841 p=12 *)
Lemma bsim_1210_00 : halts (TM_from_str "1RB---_0LC1LE_1RD0RD_1LB1RG_1RF0LE_0RB1RC_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21628857). vm_cast_no_check (eq_refl (Some true)). Qed.
