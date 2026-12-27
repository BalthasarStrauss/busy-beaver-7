(* BSIM7_4801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72085876256282 ops=26617307 p=12 *)
Lemma bsim_4801_00 : halts (TM_from_str "1RB---_0RC1LE_1RD0LA_1RE0RG_1LF0LE_1LC0LB_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26617323). vm_cast_no_check (eq_refl (Some true)). Qed.
