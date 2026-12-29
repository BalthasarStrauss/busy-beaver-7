(* BSIM7_2633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28000381336 ops=18289827 p=12 *)
Lemma bsim_2633_00 : halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_1RF1LE_0LA0LB_0LG1RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18289843). vm_cast_no_check (eq_refl (Some true)). Qed.
