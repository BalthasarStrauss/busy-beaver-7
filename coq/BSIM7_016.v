(* BSIM7_016.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1439461878369 ops=26151375 p=7 *)
Lemma bsim_016_00 : halts (TM_from_str "1RB0RF_1LC1RE_1LD0LB_1LA1LG_0RF1RA_0RB1RB_---0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26151391). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54188758270 ops=26164497 p=12 *)
Lemma bsim_016_01 : halts (TM_from_str "1RB0LF_1RC0RF_1LD1LG_---0LE_1RG1RF_1LA0RE_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164513). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36123685271 ops=26164531 p=12 *)
Lemma bsim_016_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RE1LD_1LA1LC_1RF1LA_0RF0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.
