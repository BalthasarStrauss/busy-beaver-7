(* BSIM7_1703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66200964418986 ops=25219597 p=9 *)
Lemma bsim_1703_00 : halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1LA0LE_1LC1LF_1RC0LG_1RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 25219613). vm_cast_no_check (eq_refl (Some true)). Qed.
