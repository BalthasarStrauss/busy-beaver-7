(* BSIM7_5552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23328654089567 ops=23382489 p=12 *)
Lemma bsim_5552_00 : halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1RE0LA_1RC1RE_0LB0RB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23382505). vm_cast_no_check (eq_refl (Some true)). Qed.
