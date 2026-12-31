(* BSIM7_17824.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17824) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25029685511822 ops=23889902 p=12 *)
Lemma bsim_17824_00 : halts (TM_from_str "1RB0RE_1LC0RG_0LE1LD_1LB0RG_1RF1RE_0RA1RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23889918). vm_cast_no_check (eq_refl (Some true)). Qed.
