(* BSIM7_5255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16416366742688 ops=28444122 p=12 *)
Lemma bsim_5255_00 : halts (TM_from_str "1RB0RF_0LC1RG_1RA0LD_1RE1LC_1LD---_1RD1RB_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28444138). vm_cast_no_check (eq_refl (Some true)). Qed.
