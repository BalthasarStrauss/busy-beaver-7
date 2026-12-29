(* BSIM7_11837.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9663332046009 ops=29162446 p=12 *)
Lemma bsim_11837_00 : halts (TM_from_str "1RB---_1LC1LB_1RD0LB_0RF1RE_0RC1RD_1LG0RE_0LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29162462). vm_cast_no_check (eq_refl (Some true)). Qed.
