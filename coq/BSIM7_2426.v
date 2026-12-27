(* BSIM7_2426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28730931108513 ops=33564872 p=12 *)
Lemma bsim_2426_00 : halts (TM_from_str "1RB1RE_1LC1LD_0RA0LD_1LB0LG_1RF1RE_---1RC_1RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33564888). vm_cast_no_check (eq_refl (Some true)). Qed.
