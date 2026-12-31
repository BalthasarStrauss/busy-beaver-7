(* BSIM7_18807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26062598819293 ops=24932067 p=12 *)
Lemma bsim_18807_00 : halts (TM_from_str "1RB0LE_1RC1LE_0LD0RC_0RB1LD_0LF1LG_1LB1RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24932083). vm_cast_no_check (eq_refl (Some true)). Qed.
