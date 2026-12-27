(* BSIM7_11205.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=217527312349 ops=46546609 p=12 *)
Lemma bsim_11205_00 : halts (TM_from_str "1RB1RD_1RC1LB_1LA1RF_1RG0RE_1LE0LB_1RF0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46546625). vm_cast_no_check (eq_refl (Some true)). Qed.
