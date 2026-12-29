(* BSIM7_12563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134934543177768 ops=38604603 p=12 *)
Lemma bsim_12563_00 : halts (TM_from_str "1RB0RB_1RC1RA_0LD1LE_0RG1LE_1RB1LF_1LD1LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38604619). vm_cast_no_check (eq_refl (Some true)). Qed.
