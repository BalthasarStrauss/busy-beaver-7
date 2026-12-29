(* BSIM7_14692.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14692) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41868703709 ops=24020038 p=6 *)
Lemma bsim_14692_00 : halts (TM_from_str "1RB0RA_1RC1RG_1LD1RB_0RE0LD_0LC1RF_0RA---_0LA0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24020054). vm_cast_no_check (eq_refl (Some true)). Qed.
