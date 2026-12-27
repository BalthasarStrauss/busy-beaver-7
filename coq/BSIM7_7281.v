(* BSIM7_7281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528666577838 ops=29471579 p=12 *)
Lemma bsim_7281_00 : halts (TM_from_str "1RB1RE_1RC---_0RD0RB_1RE0LB_1LF0RG_0LA0LF_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471595). vm_cast_no_check (eq_refl (Some true)). Qed.
