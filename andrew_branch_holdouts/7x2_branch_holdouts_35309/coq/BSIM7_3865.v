(* BSIM7_3865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100861150874623 ops=35243887 p=12 *)
Lemma bsim_3865_00 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1LE0RA_1LD1RE_0LA0LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35243903). vm_cast_no_check (eq_refl (Some true)). Qed.
