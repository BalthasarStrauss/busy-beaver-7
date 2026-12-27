(* BSIM7_4407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53697002117511 ops=21921001 p=12 *)
Lemma bsim_4407_00 : halts (TM_from_str "1RB0LF_1RC1LE_0RD0RE_1LD0LB_0LA0RC_1RF0LG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21921017). vm_cast_no_check (eq_refl (Some true)). Qed.
