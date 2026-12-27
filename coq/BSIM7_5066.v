(* BSIM7_5066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18500336539 ops=33346776 p=8 *)
Lemma bsim_5066_00 : halts (TM_from_str "1RB1LF_1RC0RA_1LD0RC_0LA1LE_---0LC_0LC1LG_1LA0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33346792). vm_cast_no_check (eq_refl (Some true)). Qed.
