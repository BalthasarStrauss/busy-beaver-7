(* BSIM7_15897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67547750259524 ops=26803983 p=12 *)
Lemma bsim_15897_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE0RB_1RD1LF_0LB1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803999). vm_cast_no_check (eq_refl (Some true)). Qed.
