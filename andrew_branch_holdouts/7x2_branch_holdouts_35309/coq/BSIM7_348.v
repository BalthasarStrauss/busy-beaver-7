(* BSIM7_348.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31780754773 ops=675101 p=12 *)
Lemma bsim_348_00 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF0RG_0LB0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31780754763 ops=675101 p=12 *)
Lemma bsim_348_01 : halts (TM_from_str "1RB1RD_1RC1LD_1LD0RA_1RE0LD_1RF1RG_0LB0LC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38136338107 ops=675101 p=12 *)
Lemma bsim_348_02 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LC1RB_1RF0LE_0RD0RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 675117). vm_cast_no_check (eq_refl (Some true)). Qed.
