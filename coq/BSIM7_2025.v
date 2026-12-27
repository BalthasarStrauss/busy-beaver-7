(* BSIM7_2025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134486709078 ops=29122344 p=12 *)
Lemma bsim_2025_00 : halts (TM_from_str "1RB1RC_1LC1RA_---0LD_1LE1RG_0LF1RE_0RA0LB_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29122360). vm_cast_no_check (eq_refl (Some true)). Qed.
