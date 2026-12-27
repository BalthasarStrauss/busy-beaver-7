(* BSIM7_8871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140665286755379 ops=40857195 p=7 *)
Lemma bsim_8871_00 : halts (TM_from_str "1RB---_0RC0LG_0RD0LA_1LE0RE_0LF0RC_1LB0LE_0LC0LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40857211). vm_cast_no_check (eq_refl (Some true)). Qed.
