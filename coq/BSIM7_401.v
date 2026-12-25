(* BSIM7_401.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=333185611281589 ops=55548435 p=12 *)
Lemma bsim_401_00 : halts (TM_from_str "1RB1LC_1LC0RD_1LA0LC_1RE1LA_0RB0RF_0RG0RE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55548451). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=49711259815851 ops=56085637 p=12 *)
Lemma bsim_401_01 : halts (TM_from_str "1RB1LD_1RC1RE_1LC0RA_0LA0LG_1RF---_0RB1RF_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56085653). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20152720595 ops=60985288 p=12 *)
Lemma bsim_401_02 : halts (TM_from_str "1RB0LE_1LC0RC_1LE1LD_1RE1LC_1RG1LF_0LA0LD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 60985304). vm_cast_no_check (eq_refl (Some true)). Qed.
