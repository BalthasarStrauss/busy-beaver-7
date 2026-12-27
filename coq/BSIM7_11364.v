(* BSIM7_11364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86723944043504 ops=47023888 p=10 *)
Lemma bsim_11364_00 : halts (TM_from_str "1RB1LA_1LC1RF_1RE0LD_1LC0LD_0RA1RC_1RG---_1RE0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 47023904). vm_cast_no_check (eq_refl (Some true)). Qed.
