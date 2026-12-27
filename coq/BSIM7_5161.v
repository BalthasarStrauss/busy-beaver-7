(* BSIM7_5161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46998626821240 ops=29882254 p=12 *)
Lemma bsim_5161_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_0RF1RD_0LA1RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29882270). vm_cast_no_check (eq_refl (Some true)). Qed.
