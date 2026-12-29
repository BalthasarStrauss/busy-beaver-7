(* BSIM7_14105.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14105) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=41043268709 ops=23752586 p=12 *)
Lemma bsim_14105_00 : ~ halts (TM_from_str "1RB0LC_0RC1RA_1LD1LA_0RE0LG_1RF1RD_0LA---_1RC1LG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 23752602). vm_cast_no_check (eq_refl (Some false)). Qed.
