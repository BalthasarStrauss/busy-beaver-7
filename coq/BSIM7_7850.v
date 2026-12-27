(* BSIM7_7850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78836741224407 ops=32466104 p=12 *)
Lemma bsim_7850_00 : halts (TM_from_str "1RB0RG_0RC1RF_1LD1LE_0LC0RA_1RD0LE_1RA0LB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32466120). vm_cast_no_check (eq_refl (Some true)). Qed.
