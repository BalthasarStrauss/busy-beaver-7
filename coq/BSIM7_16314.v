(* BSIM7_16314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6739805399534 ops=21279984 p=10 *)
Lemma bsim_16314_00 : halts (TM_from_str "1RB0RD_1LC0RF_1RA1LB_1LE1RD_0LC0LD_0RG1RA_---0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21280000). vm_cast_no_check (eq_refl (Some true)). Qed.
