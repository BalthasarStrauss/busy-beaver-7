(* BSIM7_605.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 605) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45354459958 ops=1469229 p=6 *)
Lemma bsim_605_00 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_0LE1LE_1LF0RG_1LC0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1469245). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80236137686 ops=1472490 p=8 *)
Lemma bsim_605_01 : halts (TM_from_str "1RB0RA_0RC0LG_1LD1LE_1LE1LB_1LA1RF_1RE0LC_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1472506). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903796916 ops=1486233 p=12 *)
Lemma bsim_605_02 : halts (TM_from_str "1RB0LF_1LC0RD_0RE1LD_0LC1RG_1RA1RE_---1LA_0RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1486249). vm_cast_no_check (eq_refl (Some true)). Qed.
