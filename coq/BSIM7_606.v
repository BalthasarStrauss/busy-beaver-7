(* BSIM7_606.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187469718782 ops=59938888 p=12 *)
Lemma bsim_606_00 : halts (TM_from_str "1RB1LG_1RC0RA_1LC1RD_0RB0RE_1RF1LG_1LA---_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59938904). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=187469719259 ops=59938972 p=12 *)
Lemma bsim_606_01 : halts (TM_from_str "1RB1LC_1LA---_0LD0LA_1RE1LC_1RF0RD_1LF1RG_0RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59938988). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=202149020182 ops=60585667 p=12 *)
Lemma bsim_606_02 : halts (TM_from_str "1RB0RE_1LC1LA_1RA1LD_0LC0LA_1RG1RF_1RC0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60585683). vm_cast_no_check (eq_refl (Some true)). Qed.
