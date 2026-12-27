(* BSIM7_5923.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5923) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16108490659942 ops=21299851 p=12 *)
Lemma bsim_5923_00 : halts (TM_from_str "1RB1LB_0RC1RF_1RD0RC_1LE1RB_0LA0LE_1RC1RG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21299867). vm_cast_no_check (eq_refl (Some true)). Qed.
