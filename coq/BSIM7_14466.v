(* BSIM7_14466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66046990090167 ops=24888324 p=7 *)
Lemma bsim_14466_00 : halts (TM_from_str "1RB1RA_0RC1RG_0RD1RC_1LE0RA_1LF0LF_1RC0LE_---0RC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24888340). vm_cast_no_check (eq_refl (Some true)). Qed.
