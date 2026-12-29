(* BSIM7_503.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11142395624 ops=954135 p=9 *)
Lemma bsim_503_00 : halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1LE0LG_1RA0RE_1LC1RE_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954151). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11142395624 ops=954135 p=9 *)
Lemma bsim_503_01 : halts (TM_from_str "1RB0RF_1LC1RF_0LE1LD_1LC0LB_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954151). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11142395629 ops=954137 p=9 *)
Lemma bsim_503_02 : halts (TM_from_str "1RB0RF_1LC0LE_0LE1LD_1LC0LB_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954153). vm_cast_no_check (eq_refl (Some true)). Qed.
