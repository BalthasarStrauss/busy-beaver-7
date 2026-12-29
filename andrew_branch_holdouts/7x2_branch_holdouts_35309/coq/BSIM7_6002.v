(* BSIM7_6002.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6002) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109894 ops=88784011 p=9 *)
Lemma bsim_6002_00 : halts (TM_from_str "1RB0LF_1LC1RD_1LB1RC_---1RE_1LA0RC_0LE0LG_1RE1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784027). vm_cast_no_check (eq_refl (Some true)). Qed.
