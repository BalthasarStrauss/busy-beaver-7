(* BSIM7_2431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73696847160065 ops=33605828 p=12 *)
Lemma bsim_2431_00 : halts (TM_from_str "1RB0LG_0RC1RA_0LD0RG_0RE0LE_1LF0RC_0LG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33605844). vm_cast_no_check (eq_refl (Some true)). Qed.
