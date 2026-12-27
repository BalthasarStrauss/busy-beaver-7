(* BSIM7_9259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84098568835837 ops=41540824 p=12 *)
Lemma bsim_9259_00 : halts (TM_from_str "1RB1RA_1RC1RD_0LB---_1RE0RA_1LF0LF_1RG1LE_1LF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41540840). vm_cast_no_check (eq_refl (Some true)). Qed.
