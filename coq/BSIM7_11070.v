(* BSIM7_11070.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11070) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97734665175240 ops=27961581 p=12 *)
Lemma bsim_11070_00 : halts (TM_from_str "1RB---_0LC0LE_1RF1RD_1LB0RD_1RC1LF_1LG1LE_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27961597). vm_cast_no_check (eq_refl (Some true)). Qed.
