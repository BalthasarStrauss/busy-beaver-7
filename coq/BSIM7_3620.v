(* BSIM7_3620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=732021072338 ops=39718533 p=12 *)
Lemma bsim_3620_00 : halts (TM_from_str "1RB1RA_0RC0LA_1LD0RA_0LE0LF_1RE1LF_0LG0LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39718549). vm_cast_no_check (eq_refl (Some true)). Qed.
