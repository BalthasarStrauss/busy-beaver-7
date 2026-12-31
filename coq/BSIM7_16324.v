(* BSIM7_16324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53104711180483 ops=21317402 p=12 *)
Lemma bsim_16324_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA1LE_1LF0LE_0RC1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21317418). vm_cast_no_check (eq_refl (Some true)). Qed.
