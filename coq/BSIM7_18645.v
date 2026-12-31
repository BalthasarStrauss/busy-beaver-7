(* BSIM7_18645.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18645) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125828778477 ops=24155906 p=12 *)
Lemma bsim_18645_00 : halts (TM_from_str "1RB1RG_1RC1LE_0LD0RA_0LA1LB_0LB1LF_1LD---_0LG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24155922). vm_cast_no_check (eq_refl (Some true)). Qed.
