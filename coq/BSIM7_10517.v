(* BSIM7_10517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130593638439648 ops=44794646 p=7 *)
Lemma bsim_10517_00 : halts (TM_from_str "1RB1LF_0LC1LG_1RC1LD_1RE0RD_1LC1LA_0LG---_0LB1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44794662). vm_cast_no_check (eq_refl (Some true)). Qed.
