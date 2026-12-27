(* BSIM7_3698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=87637036852 ops=25633839 p=12 *)
Lemma bsim_3698_00 : halts (TM_from_str "1RB1LD_1RC---_1LA1RC_0LG1LE_1LF1RG_1RF0LC_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633855). vm_cast_no_check (eq_refl (Some true)). Qed.
