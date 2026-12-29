(* BSIM7_13081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=189833769659 ops=35016960 p=12 *)
Lemma bsim_13081_00 : halts (TM_from_str "1RB1LC_1RC0RD_1LA0LB_1RE0RA_0LF1RC_1LG1LE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35016976). vm_cast_no_check (eq_refl (Some true)). Qed.
