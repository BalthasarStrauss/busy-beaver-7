(* BSIM7_4052.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4052) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66046994320051 ops=24888324 p=7 *)
Lemma bsim_4052_00 : halts (TM_from_str "1RB1RA_0RC0RG_0RD1RC_1LE0RA_1LF0LF_1RC0LE_---0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24888340). vm_cast_no_check (eq_refl (Some true)). Qed.
