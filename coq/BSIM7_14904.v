(* BSIM7_14904.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14904) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63783693243611 ops=26143062 p=7 *)
Lemma bsim_14904_00 : halts (TM_from_str "1RB0LA_0LC1RD_1LB1LA_0RE---_1RF1RE_0RC0RG_0LB1RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26143078). vm_cast_no_check (eq_refl (Some true)). Qed.
