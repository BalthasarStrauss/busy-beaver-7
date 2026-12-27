(* BSIM7_7601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108131546014978 ops=25539169 p=10 *)
Lemma bsim_7601_00 : halts (TM_from_str "1RB---_1RC0RG_0RD1RD_1RE1LA_1LF0RA_1RC0LF_0LE0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25539185). vm_cast_no_check (eq_refl (Some true)). Qed.
