(* BSIM7_6370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40776085150542 ops=38094699 p=12 *)
Lemma bsim_6370_00 : halts (TM_from_str "1RB0RF_1RC0RD_0LD0RA_1RE1LD_0RG1RA_1RC1LE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094715). vm_cast_no_check (eq_refl (Some true)). Qed.
