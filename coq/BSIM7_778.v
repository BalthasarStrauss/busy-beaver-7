(* BSIM7_778.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 778) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1435336331611 ops=41606943 p=4 *)
Lemma bsim_778_00 : halts (TM_from_str "1RB0RD_1LC0RA_1LA0LD_1LE1LG_0RF0LF_1LC0LC_0LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41606959). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=148837581118824 ops=41699265 p=12 *)
Lemma bsim_778_01 : halts (TM_from_str "1RB0LE_1RC0RF_1RD1RG_1LD0RE_1LA0LE_1RB0LD_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41699281). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=100918254734918 ops=41727430 p=12 *)
Lemma bsim_778_02 : halts (TM_from_str "1RB0RF_1LC0LC_1RD1LB_0RC1RE_1RG1RA_1RE1RF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41727446). vm_cast_no_check (eq_refl (Some true)). Qed.
