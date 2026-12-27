(* BSIM7_8919.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8919) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90919314823 ops=41062816 p=6 *)
Lemma bsim_8919_00 : halts (TM_from_str "1RB0LB_0LC1RB_1LE0RD_0RB0LG_1LA1LF_0LD1LC_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41062832). vm_cast_no_check (eq_refl (Some true)). Qed.
