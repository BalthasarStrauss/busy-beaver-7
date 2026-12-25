(* BSIM7_443.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28645746775274 ops=42199543 p=8 *)
Lemma bsim_443_00 : halts (TM_from_str "1RB0RF_0RC0LF_1LD1RF_1LE1LD_1RB0LD_1RG1RA_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42199559). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=592636862803469 ops=42664123 p=10 *)
Lemma bsim_443_01 : halts (TM_from_str "1RB1RD_0LC1RB_0LE1LD_1RE0LB_1LD0RF_1RA0RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 42664139). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29466814267 ops=42967402 p=12 *)
Lemma bsim_443_02 : halts (TM_from_str "1RB1LD_1LB1RC_1LA0RB_1RE---_1LF0RE_1LG1LC_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42967418). vm_cast_no_check (eq_refl (Some true)). Qed.
