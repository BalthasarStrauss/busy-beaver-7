(* BSIM7_17880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149697188885 ops=25062611 p=12 *)
Lemma bsim_17880_00 : halts (TM_from_str "1RB---_0LC1RE_1RD1LB_1RE0RG_1LF0RC_1LA1LE_1LE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25062627). vm_cast_no_check (eq_refl (Some true)). Qed.
