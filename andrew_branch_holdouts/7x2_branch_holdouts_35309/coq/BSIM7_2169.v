(* BSIM7_2169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11889025376780 ops=9871497 p=10 *)
Lemma bsim_2169_00 : halts (TM_from_str "1RB1LE_1RC0LB_0RD---_1LD1RE_1RF1LB_1RD1RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 9871513). vm_cast_no_check (eq_refl (Some true)). Qed.
