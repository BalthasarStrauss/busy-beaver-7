(* BSIM7_6733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12427839940 ops=190382192 p=11 *)
Lemma bsim_6733_00 : halts (TM_from_str "1RB0LE_1LC0RE_0RA0LD_1LA0LF_0LC0RE_1LG---_0RC1LD") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 190382208). vm_cast_no_check (eq_refl (Some true)). Qed.
