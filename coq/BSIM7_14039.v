(* BSIM7_14039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9821474815055 ops=20481621 p=12 *)
Lemma bsim_14039_00 : halts (TM_from_str "1RB0RB_1RC0LG_1RD---_1RE0RD_1LF0RC_0LB0LE_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20481637). vm_cast_no_check (eq_refl (Some true)). Qed.
