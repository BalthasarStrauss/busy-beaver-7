(* BSIM7_115.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086743 ops=447534 p=12 *)
Lemma bsim_115_00 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RG0RF_---0LC_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702459903 ops=447534 p=12 *)
Lemma bsim_115_01 : halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_0RE0RC_1RG1RF_---1LD_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086744 ops=447534 p=12 *)
Lemma bsim_115_02 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447550). vm_cast_no_check (eq_refl (Some true)). Qed.
