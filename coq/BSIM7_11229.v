(* BSIM7_11229.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11229) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151998302772 ops=46621282 p=6 *)
Lemma bsim_11229_00 : halts (TM_from_str "1RB0RA_1LC1RE_1LD0LB_1RA0RG_0RF0RC_1RD1LC_---0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 46621298). vm_cast_no_check (eq_refl (Some true)). Qed.
