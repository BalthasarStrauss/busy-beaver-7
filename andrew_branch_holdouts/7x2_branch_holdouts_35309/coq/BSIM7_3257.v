(* BSIM7_3257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586176323434 ops=28661172 p=12 *)
Lemma bsim_3257_00 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1RE0RA_1LD1RE_0LA0LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661188). vm_cast_no_check (eq_refl (Some true)). Qed.
