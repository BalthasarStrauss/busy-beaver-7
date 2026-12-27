(* BSIM7_6192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84816113148398 ops=35870848 p=12 *)
Lemma bsim_6192_00 : halts (TM_from_str "1RB1RE_1LC0RE_1LD1LB_1LA1LF_1RD0RB_0LG1LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35870864). vm_cast_no_check (eq_refl (Some true)). Qed.
