(* BSIM7_8678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84815787907 ops=40359921 p=12 *)
Lemma bsim_8678_00 : halts (TM_from_str "1RB0LC_0LC0RG_1RF1LD_1RE1LC_---1LA_0RA0RB_1LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40359937). vm_cast_no_check (eq_refl (Some true)). Qed.
