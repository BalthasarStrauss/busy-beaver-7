(* BSIM7_8689.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8689) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84765561429 ops=40360561 p=12 *)
Lemma bsim_8689_00 : halts (TM_from_str "1RB0RC_0RC0LA_1LD1RG_1LE0LB_---0LF_1LB1RD_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.
