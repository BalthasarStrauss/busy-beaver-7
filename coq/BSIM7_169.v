(* BSIM7_169.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783377862 ops=23227616 p=12 *)
Lemma bsim_169_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA1RB_1RE1LF_0RB0LG_0LD1RB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24107420932532 ops=26809797 p=12 *)
Lemma bsim_169_01 : halts (TM_from_str "1RB0LE_1RC1RF_0RD0RC_1RE0RC_1LA0LE_1RG---_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26809813). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87639829292348 ops=34342108 p=7 *)
Lemma bsim_169_02 : halts (TM_from_str "1RB0LA_1LC0RF_1RB1LD_0LE1RA_0RC0RE_0RD1RG_1RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
