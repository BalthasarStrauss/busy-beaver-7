(* BSIM7_693.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3161893986350 ops=29700425 p=8 *)
Lemma bsim_693_00 : halts (TM_from_str "1RB0LC_0RC0RA_1LD0RE_1LA0LD_0RF0LC_1LA1RG_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29700441). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=52806110230368 ops=29834085 p=12 *)
Lemma bsim_693_01 : halts (TM_from_str "1RB0RF_1RC1RC_1LD0LD_1RE1LC_1RB0RA_1RG1LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29834101). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=98194696825 ops=29884563 p=12 *)
Lemma bsim_693_02 : halts (TM_from_str "1RB1LE_1LC1RD_1LA1LC_1RB0RA_0LF1LG_0RB1LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29884579). vm_cast_no_check (eq_refl (Some true)). Qed.
