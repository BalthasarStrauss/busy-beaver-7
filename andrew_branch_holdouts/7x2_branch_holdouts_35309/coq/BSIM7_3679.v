(* BSIM7_3679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37370920356 ops=32413174 p=12 *)
Lemma bsim_3679_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD1RC_0LC0LA_1RF0RC_1RG0RB_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413190). vm_cast_no_check (eq_refl (Some true)). Qed.
