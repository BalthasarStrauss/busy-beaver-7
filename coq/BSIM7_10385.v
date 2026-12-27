(* BSIM7_10385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233922202734 ops=44312335 p=12 *)
Lemma bsim_10385_00 : halts (TM_from_str "1RB1LC_0RC0RF_1RD0RD_0LA1LE_0LC1LA_0RG1RA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44312351). vm_cast_no_check (eq_refl (Some true)). Qed.
