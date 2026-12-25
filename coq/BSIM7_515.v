(* BSIM7_515.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48884090976 ops=25112513 p=12 *)
Lemma bsim_515_00 : halts (TM_from_str "1RB0RE_0RC0LF_1LD0LE_1LC1RG_1RA1RD_1RE1LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48884125977 ops=25112513 p=12 *)
Lemma bsim_515_01 : halts (TM_from_str "1RB0RE_0RC0LG_1LD0LE_1LE---_1RA1RF_1LC1RC_1RE1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25112529). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45589736859 ops=25233861 p=12 *)
Lemma bsim_515_02 : halts (TM_from_str "1RB0RF_1LC1LE_---1LD_1LA1LC_1RA1RF_1RE0LG_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25233877). vm_cast_no_check (eq_refl (Some true)). Qed.
