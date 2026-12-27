(* BSIM7_11087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51395748733252 ops=30626639 p=6 *)
Lemma bsim_11087_00 : halts (TM_from_str "1RB0RD_0LC1RF_1RE0LD_1LC1LD_---0RA_1RG1LE_1LD1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30626655). vm_cast_no_check (eq_refl (Some true)). Qed.
