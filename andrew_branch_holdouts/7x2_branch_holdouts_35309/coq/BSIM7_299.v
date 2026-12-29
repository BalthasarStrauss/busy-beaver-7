(* BSIM7_299.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17023116469 ops=573822 p=8 *)
Lemma bsim_299_00 : halts (TM_from_str "1RB---_0RC0LD_1LD1RG_0LE0RD_1RB0LF_1LD1LE_1RC1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931697 ops=573822 p=8 *)
Lemma bsim_299_01 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC0LG_------") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931697 ops=573822 p=8 *)
Lemma bsim_299_02 : halts (TM_from_str "1RB0LE_0RC0RE_1LD1RF_0LA0RD_1LD1LA_1RC1LG_------") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.
