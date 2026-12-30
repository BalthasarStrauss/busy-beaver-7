(* BSIM7_768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23641241940 ops=359766577 p=12 *)
Lemma bsim_768_00 : halts (TM_from_str "1RB0LA_1RC1RD_1LB1RA_0RG0RE_1LF0RC_1LA1LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 359766593). vm_cast_no_check (eq_refl (Some true)). Qed.
