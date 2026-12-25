(* BSIM7_716.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100080200505708 ops=36661142 p=12 *)
Lemma bsim_716_00 : halts (TM_from_str "1RB0RC_0LC1RF_1LC0LD_1LE1LG_1RB0LD_0RA---_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36661158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=188808079943124 ops=36811117 p=12 *)
Lemma bsim_716_01 : halts (TM_from_str "1RB1LG_0RC1LC_1RD0LC_0RE0RF_1LF0RA_0LA---_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36811133). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=265224344783912 ops=36913823 p=12 *)
Lemma bsim_716_02 : halts (TM_from_str "1RB1LD_1RC0RG_1LD0RF_0LA1RE_---0RC_0LB1RA_0RE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36913839). vm_cast_no_check (eq_refl (Some true)). Qed.
