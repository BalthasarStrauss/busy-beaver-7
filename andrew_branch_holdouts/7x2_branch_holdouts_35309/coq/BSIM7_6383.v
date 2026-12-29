(* BSIM7_6383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23009201362 ops=117210533 p=6 *)
Lemma bsim_6383_00 : halts (TM_from_str "1RB1RB_1RC0LE_0RD0RG_1RE0RG_1LB1RF_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 117210549). vm_cast_no_check (eq_refl (Some true)). Qed.
