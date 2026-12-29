(* BSIM7_12239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855750659639 ops=39931020 p=12 *)
Lemma bsim_12239_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RA0LE_1LF1LG_1RC1LB_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39931036). vm_cast_no_check (eq_refl (Some true)). Qed.
