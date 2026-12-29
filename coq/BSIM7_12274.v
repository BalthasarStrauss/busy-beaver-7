(* BSIM7_12274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49430897185143 ops=23458667 p=7 *)
Lemma bsim_12274_00 : halts (TM_from_str "1RB1RB_1LC0RB_1RA1LD_1LE0LF_0LC1LG_1RE0RC_---1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23458683). vm_cast_no_check (eq_refl (Some true)). Qed.
