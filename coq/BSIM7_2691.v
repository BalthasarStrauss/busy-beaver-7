(* BSIM7_2691.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2691) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8383973793515 ops=23453356 p=4 *)
Lemma bsim_2691_00 : halts (TM_from_str "1RB0LF_0RC1RC_0LD1LF_1RE0RA_1LE1LA_1RG0LA_0RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23453372). vm_cast_no_check (eq_refl (Some true)). Qed.
