(* BSIM7_15238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115037165061831 ops=24694511 p=12 *)
Lemma bsim_15238_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RE1LD_0LC0LF_0RD0RA_1LB1LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24694527). vm_cast_no_check (eq_refl (Some true)). Qed.
