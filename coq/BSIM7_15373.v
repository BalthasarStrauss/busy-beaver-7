(* BSIM7_15373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12130247808284 ops=26473073 p=12 *)
Lemma bsim_15373_00 : halts (TM_from_str "1RB0RE_1LC1LG_1RA0LD_0LB1LC_0RF---_1RA0LA_1RC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26473089). vm_cast_no_check (eq_refl (Some true)). Qed.
