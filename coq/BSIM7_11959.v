(* BSIM7_11959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66039522789093 ops=23617617 p=8 *)
Lemma bsim_11959_00 : halts (TM_from_str "1RB0RF_1LC1LF_1LF0LD_1LE1LG_1LA0RD_1LD1RA_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23617633). vm_cast_no_check (eq_refl (Some true)). Qed.
