(* BSIM7_4105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75091388005828 ops=43579488 p=12 *)
Lemma bsim_4105_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB1LF_0RE0RA_0LD0LG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43579504). vm_cast_no_check (eq_refl (Some true)). Qed.
