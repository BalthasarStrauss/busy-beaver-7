(* BSIM7_5987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148019824192 ops=88784011 p=9 *)
Lemma bsim_5987_00 : halts (TM_from_str "1RB0LE_1LC---_1RD1RC_1LA0RG_1LA0LF_1RD1LF_1LB1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784027). vm_cast_no_check (eq_refl (Some true)). Qed.
