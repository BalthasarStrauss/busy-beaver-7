(* BSIM7_851.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173424496972039 ops=46986532 p=10 *)
Lemma bsim_851_00 : halts (TM_from_str "1RB0LB_0LC---_1LE1RD_0RC0RD_1LF0LD_1LG1LC_0LA0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46986548). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=326760469659340 ops=47169146 p=12 *)
Lemma bsim_851_01 : halts (TM_from_str "1RB1RG_0LC1RF_1LD1RD_1RE0LD_1RF1RC_0RB0RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47169162). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=156163572743240 ops=47225503 p=12 *)
Lemma bsim_851_02 : halts (TM_from_str "1RB1LD_1RC1RD_1LD1RG_1RF0LE_1LD0LE_0RA1RF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47225519). vm_cast_no_check (eq_refl (Some true)). Qed.
