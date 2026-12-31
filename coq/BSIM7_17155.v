(* BSIM7_17155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=161981866923 ops=23817319 p=8 *)
Lemma bsim_17155_00 : halts (TM_from_str "1RB1RG_1LC0RC_0RD1LD_1LE1RE_0RF0LC_0RA1RF_---0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23817335). vm_cast_no_check (eq_refl (Some true)). Qed.
