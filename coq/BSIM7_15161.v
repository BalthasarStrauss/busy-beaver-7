(* BSIM7_15161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47242599760938 ops=25614200 p=7 *)
Lemma bsim_15161_00 : halts (TM_from_str "1RB---_1LC0LF_1RG0LD_0LE1LA_0RF1LC_1LG0RG_0LB0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25614216). vm_cast_no_check (eq_refl (Some true)). Qed.
