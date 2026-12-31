(* BSIM7_15548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104456609814707 ops=21292680 p=12 *)
Lemma bsim_15548_00 : halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_0RE0RG_1LF1LG_1LB0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21292696). vm_cast_no_check (eq_refl (Some true)). Qed.
