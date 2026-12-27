(* BSIM7_11378.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11378) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65868857683581 ops=47128274 p=12 *)
Lemma bsim_11378_00 : halts (TM_from_str "1RB1LG_1RC0LF_0RD0RC_1LD1LE_0LA0RB_1LB0LF_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47128290). vm_cast_no_check (eq_refl (Some true)). Qed.
