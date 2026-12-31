(* BSIM7_16282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37367867546 ops=21098993 p=12 *)
Lemma bsim_16282_00 : halts (TM_from_str "1RB1RE_0LC0RE_0LD1LC_1RE1LE_1RA1LF_0RF1RG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21099009). vm_cast_no_check (eq_refl (Some true)). Qed.
