(* BSIM7_12724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84281755461886 ops=33787295 p=12 *)
Lemma bsim_12724_00 : halts (TM_from_str "1RB1LG_1RC1RB_0LD1RE_1LA1LE_1LF0LD_1LB0RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33787311). vm_cast_no_check (eq_refl (Some true)). Qed.
