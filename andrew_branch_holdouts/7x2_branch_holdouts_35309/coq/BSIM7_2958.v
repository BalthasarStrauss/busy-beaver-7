(* BSIM7_2958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110684149 ops=26151919 p=12 *)
Lemma bsim_2958_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_1LE1LC_1RF---_1LG1RF_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
