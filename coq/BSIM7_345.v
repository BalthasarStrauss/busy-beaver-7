(* BSIM7_345.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 345) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127736608214126 ops=63549883 p=12 *)
Lemma bsim_345_00 : halts (TM_from_str "1RB1RA_1RC0RF_0RD0LF_0RE1RG_1LB---_1LC1LF_0RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 63549899). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512115085215 ops=66304257 p=10 *)
Lemma bsim_345_01 : halts (TM_from_str "1RB1LB_1LC0RD_0LE1LA_0LA1RA_0LF1RA_0LD0LG_---0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 66304273). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=329633546659 ops=89304117 p=12 *)
Lemma bsim_345_02 : halts (TM_from_str "1RB0RE_1RC1LF_0RD0RG_1RE---_1LB0LE_0RE1LF_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 89304133). vm_cast_no_check (eq_refl (Some true)). Qed.
