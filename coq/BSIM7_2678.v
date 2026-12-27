(* BSIM7_2678.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2678) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28621112000454 ops=21690722 p=12 *)
Lemma bsim_2678_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE0RB_0RF1RA_1LB1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21690738). vm_cast_no_check (eq_refl (Some true)). Qed.
