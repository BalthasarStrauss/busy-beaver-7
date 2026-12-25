(* BSIM7_938.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29746221579076 ops=29167509 p=12 *)
Lemma bsim_938_00 : halts (TM_from_str "1RB0LE_1LC1RC_0LE0LD_0LC1LD_1RE1RF_1RG0RE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29167525). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70621118807 ops=29269078 p=12 *)
Lemma bsim_938_01 : halts (TM_from_str "1RB0LF_1LC1LD_1RD1LC_---1RE_1RG1RA_1RC1LA_0LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29269094). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25856993837 ops=29357041 p=4 *)
Lemma bsim_938_02 : halts (TM_from_str "1RB0RF_1LC0RC_0LE0LD_0LB1LB_1LA---_1RG1LG_1RA0RA") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 29357057). vm_cast_no_check (eq_refl (Some true)). Qed.
