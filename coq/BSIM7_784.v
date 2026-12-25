(* BSIM7_784.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14207168753120 ops=42858183 p=6 *)
Lemma bsim_784_00 : halts (TM_from_str "1RB1RE_0RC0RF_1LC1RD_1RA0LE_0RA0LD_0RG---_1RB1RC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 42858199). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=175921986284983 ops=42921985 p=8 *)
Lemma bsim_784_01 : halts (TM_from_str "1RB---_1LC1LB_1RG0LD_1RE1LA_0RF1RG_0LA1RE_0RE0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42922001). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=146528138272218 ops=43171545 p=12 *)
Lemma bsim_784_02 : halts (TM_from_str "1RB0RF_0LC1LB_1LE1LD_1RB0LD_1LF1LG_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43171561). vm_cast_no_check (eq_refl (Some true)). Qed.
