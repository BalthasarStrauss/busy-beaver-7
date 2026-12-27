(* BSIM7_3683.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23607526098866 ops=24775626 p=12 *)
Lemma bsim_3683_00 : halts (TM_from_str "1RB1LC_1RC0RF_1RD1LG_0LE0RA_0LF1LE_1RA0LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775642). vm_cast_no_check (eq_refl (Some true)). Qed.
