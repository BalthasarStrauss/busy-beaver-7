(* BSIM7_953.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=234734785088 ops=1685052 p=12 *)
Lemma bsim_953_00 : halts (TM_from_str "1RB---_1RC0LD_1RD0RE_1LB1LD_0LA1RF_1RG0RB_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1685068). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125343761 ops=1707729 p=12 *)
Lemma bsim_953_01 : halts (TM_from_str "1RB0LE_1LC1RF_0RD0LC_0LB1RE_1RF1RB_0RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707745). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126945281 ops=1707729 p=12 *)
Lemma bsim_953_02 : halts (TM_from_str "1RB0LG_1LC1RF_0RD0LC_0LB1RE_1RF1RB_0RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1707745). vm_cast_no_check (eq_refl (Some true)). Qed.
