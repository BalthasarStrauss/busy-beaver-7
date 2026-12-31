(* BSIM7_15930.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15930) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158633588871786 ops=27744914 p=10 *)
Lemma bsim_15930_00 : halts (TM_from_str "1RB1RE_1LC---_0RF1LD_1RE0LA_1LG0RC_1LG0LB_1RA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27744930). vm_cast_no_check (eq_refl (Some true)). Qed.
