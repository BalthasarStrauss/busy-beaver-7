(* BSIM7_15291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95911163364643 ops=20629491 p=12 *)
Lemma bsim_15291_00 : halts (TM_from_str "1RB1LE_0LC1LF_0RA1RD_1LA0RD_1RC1LG_---0LB_1LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20629507). vm_cast_no_check (eq_refl (Some true)). Qed.
