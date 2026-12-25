(* BSIM7_492.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 492) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155921693941922 ops=54396663 p=9 *)
Lemma bsim_492_00 : halts (TM_from_str "1RB0LA_1LC1RF_1RG0LD_1LE1LA_0RD1RC_0RB1RE_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 54396679). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=125100105225616 ops=57320810 p=12 *)
Lemma bsim_492_01 : halts (TM_from_str "1RB1RD_1LC1RE_1RD1LB_0RA1LE_1RF0LC_1LD0RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57320826). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=146926033085 ops=58690179 p=10 *)
Lemma bsim_492_02 : halts (TM_from_str "1RB1RG_1LC0RE_0LC0LD_1RA1LA_1LB1RF_0LF0RD_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 58690195). vm_cast_no_check (eq_refl (Some true)). Qed.
