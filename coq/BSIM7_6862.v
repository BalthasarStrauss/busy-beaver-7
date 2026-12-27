(* BSIM7_6862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8571029344150 ops=28695544 p=8 *)
Lemma bsim_6862_00 : halts (TM_from_str "1RB0LD_0RC1RF_1LD---_1RE0LE_0LF1LD_0RG1LA_0RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28695560). vm_cast_no_check (eq_refl (Some true)). Qed.
