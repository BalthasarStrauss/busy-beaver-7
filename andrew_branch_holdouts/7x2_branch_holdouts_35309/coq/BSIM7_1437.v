(* BSIM7_1437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233836343777 ops=2441728 p=12 *)
Lemma bsim_1437_00 : halts (TM_from_str "1RB0LC_1RC0RF_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2441744). vm_cast_no_check (eq_refl (Some true)). Qed.
