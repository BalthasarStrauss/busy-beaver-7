(* BSIM7_752.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516772 ops=34342108 p=7 *)
Lemma bsim_752_00 : halts (TM_from_str "1RB1LC_1LA0RF_0LD1RG_0RE0RG_1RB---_0RC1RE_1RB0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64291218193119 ops=34646978 p=12 *)
Lemma bsim_752_01 : halts (TM_from_str "1RB0LD_0RC0RB_1LD1RB_1LE0LG_0LF1LD_1LA1RF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34646994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8141592914244 ops=35158846 p=12 *)
Lemma bsim_752_02 : halts (TM_from_str "1RB0LC_1RC1LF_1LA0RD_1RE1RG_0LE0RB_1RD0LA_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35158862). vm_cast_no_check (eq_refl (Some true)). Qed.
