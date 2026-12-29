(* BSIM7_579.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65457330640 ops=1228761 p=12 *)
Lemma bsim_579_00 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1LG_1RF0RA_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330640 ops=1228761 p=12 *)
Lemma bsim_579_01 : halts (TM_from_str "1RB0LD_1RC0RD_1LA0RE_0LA1LD_1RF1RG_1RF0RA_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330643 ops=1228761 p=12 *)
Lemma bsim_579_02 : halts (TM_from_str "1RB0LD_1RC0RG_1LA0RE_0LA1LD_1RF0RC_1RF0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.
