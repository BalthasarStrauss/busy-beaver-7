(* BSIM7_1515.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34908361567927 ops=24487823 p=12 *)
Lemma bsim_1515_00 : halts (TM_from_str "1RB1RA_1RC0RG_0LD1LB_---1LE_0RA0LF_0LB1LC_1LE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24487839). vm_cast_no_check (eq_refl (Some true)). Qed.
