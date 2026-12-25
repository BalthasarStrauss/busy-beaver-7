(* BSIM7_514.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90614178316 ops=24962416 p=12 *)
Lemma bsim_514_00 : halts (TM_from_str "1RB1RF_1RC0RA_1LD---_1LF0LE_0RA1LE_1RA0LG_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24962432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=60417834781 ops=24963661 p=12 *)
Lemma bsim_514_01 : halts (TM_from_str "1RB0RB_0LC1RB_1LE1LD_1LC0RG_1LF0LC_1RA---_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24963677). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38943931063 ops=25078817 p=12 *)
Lemma bsim_514_02 : halts (TM_from_str "1RB0LE_1LC1RA_0LB0LD_1RC0RE_1LF1LA_1RG0RB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25078833). vm_cast_no_check (eq_refl (Some true)). Qed.
