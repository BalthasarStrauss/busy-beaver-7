(* BSIM7_12043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138729012440 ops=33947922 p=12 *)
Lemma bsim_12043_00 : halts (TM_from_str "1RB1LE_1LC1RE_1LD1RC_---0LA_0LF0RB_0LG1RG_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33947938). vm_cast_no_check (eq_refl (Some true)). Qed.
