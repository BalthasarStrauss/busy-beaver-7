(* BSIM7_729.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57061849069136 ops=23842136 p=10 *)
Lemma bsim_729_00 : halts (TM_from_str "1RB---_1LC0RG_1RF0LD_1LE1RB_0LB1LA_0RD0RF_1LB1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23842152). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=59677608603936 ops=23848832 p=10 *)
Lemma bsim_729_01 : halts (TM_from_str "1RB1LC_0RC0RG_1RD0LF_1LE0RA_0LA0LE_1RC0RE_0LF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23848848). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=208473738443 ops=23987170 p=8 *)
Lemma bsim_729_02 : halts (TM_from_str "1RB1RG_1RC0RB_1LD1RA_0LE0LD_1RE1LF_0RC0RC_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23987186). vm_cast_no_check (eq_refl (Some true)). Qed.
