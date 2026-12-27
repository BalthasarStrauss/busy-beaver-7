(* BSIM7_10243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104274900431809 ops=43889310 p=12 *)
Lemma bsim_10243_00 : halts (TM_from_str "1RB1RG_0LC---_1LF1RD_0RE0RG_1RC0LA_0LA0LF_1LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889326). vm_cast_no_check (eq_refl (Some true)). Qed.
