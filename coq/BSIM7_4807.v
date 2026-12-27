(* BSIM7_4807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64628506769187 ops=27143416 p=6 *)
Lemma bsim_4807_00 : halts (TM_from_str "1RB0LB_1LC1RG_0LF0LD_1LE0LF_1LC---_1LG0RG_1LA0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27143432). vm_cast_no_check (eq_refl (Some true)). Qed.
