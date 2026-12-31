(* BSIM7_17394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19330158643258 ops=21299851 p=12 *)
Lemma bsim_17394_00 : halts (TM_from_str "1RB1LB_0RC1RF_1RD0RC_1LE1RB_0LA0LE_1RC0RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299867). vm_cast_no_check (eq_refl (Some true)). Qed.
