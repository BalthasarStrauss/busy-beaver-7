(* BSIM7_14419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5128931698704 ops=21135429 p=12 *)
Lemma bsim_14419_00 : halts (TM_from_str "1RB---_1RC0RA_0LD1LF_0LF0LE_1LD1LC_0RG0LB_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21135445). vm_cast_no_check (eq_refl (Some true)). Qed.
