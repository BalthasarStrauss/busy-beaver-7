(* BSIM7_156.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931699 ops=573823 p=8 *)
Lemma bsim_156_00 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573839). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931698 ops=573823 p=8 *)
Lemma bsim_156_01 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1LG---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573839). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931698 ops=573823 p=8 *)
Lemma bsim_156_02 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1RG_1RG---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573839). vm_cast_no_check (eq_refl (Some true)). Qed.
