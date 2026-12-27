(* BSIM7_9001.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9001) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42968676367862 ops=41348084 p=8 *)
Lemma bsim_9001_00 : halts (TM_from_str "1RB1LF_1LC1RE_0LF0LD_1LA1RB_0RB1LD_1LG0LA_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41348100). vm_cast_no_check (eq_refl (Some true)). Qed.
