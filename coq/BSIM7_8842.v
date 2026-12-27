(* BSIM7_8842.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8842) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162791530586218 ops=40760274 p=12 *)
Lemma bsim_8842_00 : halts (TM_from_str "1RB1LA_1RC0LB_0RD1LF_1RE1RD_0RF1RG_1LF1RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40760290). vm_cast_no_check (eq_refl (Some true)). Qed.
