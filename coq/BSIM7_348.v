(* BSIM7_348.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241444454946430 ops=47471726 p=12 *)
Lemma bsim_348_00 : halts (TM_from_str "1RB1RD_1LC0RA_1LC0LD_1RE1RG_1RF0LE_0RC0RB_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47471742). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=151242233201 ops=59558864 p=12 *)
Lemma bsim_348_01 : halts (TM_from_str "1RB1LG_0RC1LG_1LD0RA_1LE1LF_1RF1LD_---0RA_0LA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59558880). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=988849815394040 ops=64888570 p=12 *)
Lemma bsim_348_02 : halts (TM_from_str "1RB0LD_1LC1RA_1LE0LD_0LC0RF_1RD0LC_1RF1LG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64888586). vm_cast_no_check (eq_refl (Some true)). Qed.
