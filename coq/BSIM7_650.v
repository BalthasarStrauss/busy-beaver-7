(* BSIM7_650.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53830113094253 ops=27636359 p=10 *)
Lemma bsim_650_00 : halts (TM_from_str "1RB0RD_1RC0LD_1LB1RF_1RF0LE_1LD0LD_1RA1RG_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27636375). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49028846759 ops=27711579 p=6 *)
Lemma bsim_650_01 : halts (TM_from_str "1RB0RG_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB---_0LC1RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27711595). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=130374865756155 ops=27868643 p=12 *)
Lemma bsim_650_02 : halts (TM_from_str "1RB0LC_1LC0RE_1LA0LD_0RB0LA_0RF1RB_1RG0LD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27868659). vm_cast_no_check (eq_refl (Some true)). Qed.
