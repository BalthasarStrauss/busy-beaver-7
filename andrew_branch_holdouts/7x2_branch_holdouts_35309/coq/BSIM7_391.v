(* BSIM7_391.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29408811559 ops=709669 p=12 *)
Lemma bsim_391_00 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 709685). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29408811588 ops=709671 p=12 *)
Lemma bsim_391_01 : halts (TM_from_str "1RB1LD_1RC1RE_1LA---_1LA0LD_0RF0RD_1RG0RD_1RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 709687). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29408811588 ops=709671 p=12 *)
Lemma bsim_391_02 : halts (TM_from_str "1RB1RD_1RC1RF_1LD---_1RB1LE_1LD0LE_0RG0RE_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 709687). vm_cast_no_check (eq_refl (Some true)). Qed.
