(* BSIM7_13174.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13174) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=133325118339 ops=28160179 p=12 *)
Lemma bsim_13174_00 : halts (TM_from_str "1RB1RG_0LC1LC_1RA1RD_1RE0RA_1LF1RD_---1LG_0LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28160195). vm_cast_no_check (eq_refl (Some true)). Qed.
