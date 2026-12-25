(* BSIM7_081.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 81) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=370932998077 ops=75806621 p=12 *)
Lemma bsim_081_00 : halts (TM_from_str "1RB1RG_1LC1RE_1LD0LB_1RE1LC_0RA1RF_---1RE_1LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806637). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=494552582254 ops=75806676 p=12 *)
Lemma bsim_081_01 : halts (TM_from_str "1RB1LG_1LC1LD_1LD0LB_1RE0RF_1LA1RD_1RD0LA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75806692). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125347911174 ops=77348423 p=4 *)
Lemma bsim_081_02 : halts (TM_from_str "1RB0RC_0RC0RD_1LA0LF_1RE0RB_1RC1RG_1LC1LF_1RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 77348439). vm_cast_no_check (eq_refl (Some true)). Qed.
