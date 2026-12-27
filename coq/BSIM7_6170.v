(* BSIM7_6170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=268622410106926 ops=32305655 p=12 *)
Lemma bsim_6170_00 : halts (TM_from_str "1RB0RC_0RC---_1RD0LE_1RE1RC_1LF0RG_1RA0LF_0LA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32305671). vm_cast_no_check (eq_refl (Some true)). Qed.
