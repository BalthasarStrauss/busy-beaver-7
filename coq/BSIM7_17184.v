(* BSIM7_17184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12302647870347 ops=23962048 p=12 *)
Lemma bsim_17184_00 : halts (TM_from_str "1RB1RB_1LC0RB_1LD1LC_1RA1LE_---0LF_0LG1LG_0LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23962064). vm_cast_no_check (eq_refl (Some true)). Qed.
