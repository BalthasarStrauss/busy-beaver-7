(* BSIM7_12586.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39335610127943 ops=40752793 p=12 *)
Lemma bsim_12586_00 : halts (TM_from_str "1RB0LE_0RC1RB_1RD0RG_0LE---_1LA0LF_1LE1RF_1RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40752809). vm_cast_no_check (eq_refl (Some true)). Qed.
