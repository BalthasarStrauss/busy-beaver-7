(* BSIM7_12944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164101079753001 ops=41733839 p=12 *)
Lemma bsim_12944_00 : halts (TM_from_str "1RB1RA_1RC1LC_1LD1LF_0LA0LE_---1LB_1LG0RA_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41733855). vm_cast_no_check (eq_refl (Some true)). Qed.
