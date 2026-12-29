(* BSIM7_12589.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12589) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162791533948520 ops=40760274 p=12 *)
Lemma bsim_12589_00 : halts (TM_from_str "1RB1LA_1RC0LB_0RD1RA_1RE1RD_0RF1RG_1LF1RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40760290). vm_cast_no_check (eq_refl (Some true)). Qed.
