(* BSIM7_994.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38311706068151 ops=34925453 p=12 *)
Lemma bsim_994_00 : halts (TM_from_str "1RB---_0RC1LF_1RD0RC_0RE1RD_1LF1RG_0LB0LF_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34925469). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=60563971655967 ops=34928307 p=12 *)
Lemma bsim_994_01 : halts (TM_from_str "1RB1RF_1LC---_1LE0LD_1LC1LD_0RA1RE_1RC1RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34928323). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=410125794573 ops=35000847 p=4 *)
Lemma bsim_994_02 : halts (TM_from_str "1RB1RG_1RC0RD_1LD1RD_1RF0LE_1LD0LE_0RB0RA_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35000863). vm_cast_no_check (eq_refl (Some true)). Qed.
