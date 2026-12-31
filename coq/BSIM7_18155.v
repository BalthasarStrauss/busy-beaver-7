(* BSIM7_18155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176982390 ops=21075843 p=12 *)
Lemma bsim_18155_00 : halts (TM_from_str "1RB1RE_1LC1RB_0LE1LD_1LC0LF_1RE0RB_1LG0LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21075859). vm_cast_no_check (eq_refl (Some true)). Qed.
