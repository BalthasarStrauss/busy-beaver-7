(* BSIM7_6448.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44021068362101 ops=30098682 p=10 *)
Lemma bsim_6448_00 : halts (TM_from_str "1RB0RD_1LC1LB_1RD0LB_1LG1RE_0RF1RG_---1RA_1RF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30098698). vm_cast_no_check (eq_refl (Some true)). Qed.
