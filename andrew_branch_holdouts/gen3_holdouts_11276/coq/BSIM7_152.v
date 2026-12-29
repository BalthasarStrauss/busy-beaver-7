(* BSIM7_152.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=17022931653 ops=573822 p=8 *)
Lemma bsim_152_00 : ~ halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1LG_---1RF") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=17022931699 ops=573823 p=8 *)
Lemma bsim_152_01 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0LG---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573839). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931698 ops=573823 p=8 *)
Lemma bsim_152_02 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0RG_0RG---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573839). vm_cast_no_check (eq_refl (Some true)). Qed.
