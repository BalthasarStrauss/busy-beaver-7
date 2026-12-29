(* BSIM7_6279.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6279) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148107282258 ops=108885350 p=4 *)
Lemma bsim_6279_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA1LD_1LE1RA_0LB1LG_1LB0RG_0RA---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 108885366). vm_cast_no_check (eq_refl (Some true)). Qed.
