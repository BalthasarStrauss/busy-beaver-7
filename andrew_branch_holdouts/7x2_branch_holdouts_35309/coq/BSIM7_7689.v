(* BSIM7_7689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11692799069648278 ops=464766702 p=12 *)
Lemma bsim_7689_00 : halts (TM_from_str "1RB1RE_1RC0RG_0RD0RB_1RE0LB_1LF1RC_0LA0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 464766718). vm_cast_no_check (eq_refl (Some true)). Qed.
