(* BSIM7_324.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18993973103872 ops=20284099 p=10 *)
Lemma bsim_324_00 : halts (TM_from_str "1RB0RC_0RC1RF_1LD1RG_1LE0LD_1RF1LD_0RA1RB_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20284115). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3673526281586 ops=21265528 p=7 *)
Lemma bsim_324_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LA1RD_0RB1RE_1LA0RC_1RG0RD_---1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21265544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29420909465506 ops=32885694 p=12 *)
Lemma bsim_324_02 : halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RB_1RF0RG_1RA1RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32885710). vm_cast_no_check (eq_refl (Some true)). Qed.
