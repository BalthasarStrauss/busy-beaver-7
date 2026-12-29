(* BSIM7_133.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10760584686 ops=463484 p=12 *)
Lemma bsim_133_00 : halts (TM_from_str "1RB1LE_0RC---_1LD1RF_0LA1LD_1RD0LG_0RC0RF_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760584686 ops=463484 p=12 *)
Lemma bsim_133_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_1RF0LG_0LA1LF_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10760584685 ops=463484 p=12 *)
Lemma bsim_133_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA1LD_1RD0LF_0LE0LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463500). vm_cast_no_check (eq_refl (Some true)). Qed.
