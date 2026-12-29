(* BSIM7_4376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92699624685258 ops=48629217 p=12 *)
Lemma bsim_4376_00 : halts (TM_from_str "1RB1RF_1RC0LE_1RD1RF_1RE0RG_1LB1LE_1RA0RB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48629233). vm_cast_no_check (eq_refl (Some true)). Qed.
