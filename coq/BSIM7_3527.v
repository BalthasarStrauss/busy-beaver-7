(* BSIM7_3527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81339809610628 ops=28207371 p=12 *)
Lemma bsim_3527_00 : halts (TM_from_str "1RB0RE_0RC1RC_1RD0RB_1LE0RC_1LA1LF_0LC1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28207387). vm_cast_no_check (eq_refl (Some true)). Qed.
