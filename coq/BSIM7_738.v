(* BSIM7_738.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 738) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39493935411 ops=28503273 p=10 *)
Lemma bsim_738_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0LD_0LA0RA_0LF1LG_0LC0RG_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28503289). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64532256673510 ops=28639301 p=12 *)
Lemma bsim_738_01 : halts (TM_from_str "1RB1LD_0LC1LF_0LD1LB_1RE0LF_0RA1RD_0LG0RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28639317). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131906198552696 ops=29062539 p=12 *)
Lemma bsim_738_02 : halts (TM_from_str "1RB0LE_1RC0RF_0LD---_1RE0RE_1LA0LA_1RD1RG_1RD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29062555). vm_cast_no_check (eq_refl (Some true)). Qed.
