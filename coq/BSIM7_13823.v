(* BSIM7_13823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78515668662804 ops=22329563 p=12 *)
Lemma bsim_13823_00 : halts (TM_from_str "1RB---_1RC0LA_1RD0RB_1LE1RF_1LC0LE_1LG0LF_0LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22329579). vm_cast_no_check (eq_refl (Some true)). Qed.
