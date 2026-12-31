(* BSIM7_17873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136024957610 ops=25047273 p=12 *)
Lemma bsim_17873_00 : halts (TM_from_str "1RB1RD_0LC1LB_1RE0LD_0RB1LG_0RF1RC_1LA1RE_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25047289). vm_cast_no_check (eq_refl (Some true)). Qed.
