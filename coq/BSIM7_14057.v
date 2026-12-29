(* BSIM7_14057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6526954799631 ops=21927647 p=8 *)
Lemma bsim_14057_00 : halts (TM_from_str "1RB1LD_1LC---_0LE1RD_0RC1RD_1LF0RB_1RC1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21927663). vm_cast_no_check (eq_refl (Some true)). Qed.
