(* BSIM7_2395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923329130874 ops=33065193 p=12 *)
Lemma bsim_2395_00 : halts (TM_from_str "1RB1LF_1RC1RF_1LD0RA_---1RE_1LF1LE_0LG0LC_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.
