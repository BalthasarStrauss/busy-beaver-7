(* BSIM7_6800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12931558016296 ops=21987846 p=7 *)
Lemma bsim_6800_00 : halts (TM_from_str "1RB0LC_1LA0RA_1LD0RB_1RE0LD_1RG1RF_1RG---_1RA0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21987862). vm_cast_no_check (eq_refl (Some true)). Qed.
