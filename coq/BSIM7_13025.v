(* BSIM7_13025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66695896145542 ops=28451964 p=12 *)
Lemma bsim_13025_00 : halts (TM_from_str "1RB1LE_1RC1LF_1LD0RC_0LB0LA_1LA0RD_---0LG_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28451980). vm_cast_no_check (eq_refl (Some true)). Qed.
