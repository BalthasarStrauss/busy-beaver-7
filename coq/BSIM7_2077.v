(* BSIM7_2077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74991374538538 ops=29710732 p=7 *)
Lemma bsim_2077_00 : halts (TM_from_str "1RB1RC_1LC0LB_1RD1LB_1RF0RE_1RG0RA_0LB---_1LC0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29710748). vm_cast_no_check (eq_refl (Some true)). Qed.
