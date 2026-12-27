(* BSIM7_3100.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3100) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=289917171510 ops=37193408 p=8 *)
Lemma bsim_3100_00 : halts (TM_from_str "1RB1LB_0LC0LD_1RA1LC_0LE0RA_1RE1RF_1LC1RG_---0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37193424). vm_cast_no_check (eq_refl (Some true)). Qed.
