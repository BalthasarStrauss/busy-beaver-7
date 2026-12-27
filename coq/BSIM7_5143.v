(* BSIM7_5143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1649839109095 ops=27570464 p=8 *)
Lemma bsim_5143_00 : halts (TM_from_str "1RB1LC_0RC1RD_1LA0RF_1RE1RG_0LC---_1RC0LE_1RB0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27570480). vm_cast_no_check (eq_refl (Some true)). Qed.
