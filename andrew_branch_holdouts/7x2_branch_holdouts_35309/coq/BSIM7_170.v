(* BSIM7_170.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14130931959 ops=479010 p=10 *)
Lemma bsim_170_00 : halts (TM_from_str "1RB1LB_1LC0RG_---0LD_1LE1LA_1LF0RE_1RB0LE_1LB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14130931958 ops=479010 p=10 *)
Lemma bsim_170_01 : halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE1LA_1LF0RE_1RB0LE_1LB0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 479026). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18676334329 ops=479070 p=12 *)
Lemma bsim_170_02 : halts (TM_from_str "1RB1LE_1LC0RB_0RD0LD_1LA1RB_1RC0LF_0LG---_1RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 479086). vm_cast_no_check (eq_refl (Some true)). Qed.
