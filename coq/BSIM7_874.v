(* BSIM7_874.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 874) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103075654031146 ops=25863252 p=12 *)
Lemma bsim_874_00 : halts (TM_from_str "1RB1RC_1RC0LD_1LB0RF_1LE0LB_0RF0LB_0RA0RG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25863268). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39334431238749 ops=26030159 p=12 *)
Lemma bsim_874_01 : halts (TM_from_str "1RB0RC_1LA0LD_0RF1RD_1LE1RA_0LC0LE_1RA0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26030175). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12409261423239 ops=26155247 p=12 *)
Lemma bsim_874_02 : halts (TM_from_str "1RB0RG_1LC1LD_0RD0LC_1LB1RE_---1RF_1LA1RF_0RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26155263). vm_cast_no_check (eq_refl (Some true)). Qed.
