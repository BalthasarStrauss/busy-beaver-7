(* BSIM7_586.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 586) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287950090512639 ops=53880480 p=12 *)
Lemma bsim_586_00 : halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_1LE0RB_1LA0LF_0RD0RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 53880496). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=225794321400 ops=54078665 p=12 *)
Lemma bsim_586_01 : halts (TM_from_str "1RB1LD_1RC0RG_1LA0RE_0LA0LB_0RA1RF_0RB0RA_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54078681). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=180622518778 ops=54078665 p=12 *)
Lemma bsim_586_02 : halts (TM_from_str "1RB1LD_1RC1RF_1LA1RE_0LA0LB_1RG0RD_0RB0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54078681). vm_cast_no_check (eq_refl (Some true)). Qed.
