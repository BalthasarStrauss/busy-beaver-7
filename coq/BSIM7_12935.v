(* BSIM7_12935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30821435844939 ops=41514173 p=8 *)
Lemma bsim_12935_00 : halts (TM_from_str "1RB0LD_1LC1RF_0RA1LD_1RC0LE_1RC1LE_1RG0RB_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514189). vm_cast_no_check (eq_refl (Some true)). Qed.
