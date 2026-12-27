(* BSIM7_5752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16785138561263 ops=23950520 p=12 *)
Lemma bsim_5752_00 : halts (TM_from_str "1RB0RA_1RC0RF_0RD1RF_1RE0RG_1LF0LE_1RA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23950536). vm_cast_no_check (eq_refl (Some true)). Qed.
