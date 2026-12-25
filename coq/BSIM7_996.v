(* BSIM7_996.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 996) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1584619980091 ops=35147720 p=12 *)
Lemma bsim_996_00 : halts (TM_from_str "1RB0RC_1LC1LD_0RD0RB_0LE1RA_1LC1LF_1LE1LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35147736). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=86109749784 ops=35184953 p=6 *)
Lemma bsim_996_01 : ~ halts (TM_from_str "1RB1RA_1LC0RA_0RE0LD_0LC1LB_1RE1RF_0RA1RG_1RE---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 35184969). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=1456015300260 ops=35232810 p=8 *)
Lemma bsim_996_02 : halts (TM_from_str "1RB1RG_1LC0RD_0LD0LB_1RE0LB_0RF0RA_1LG1LD_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35232826). vm_cast_no_check (eq_refl (Some true)). Qed.
