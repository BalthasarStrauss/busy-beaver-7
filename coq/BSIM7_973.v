(* BSIM7_973.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 973) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19013478422404 ops=29081507 p=12 *)
Lemma bsim_973_00 : halts (TM_from_str "1RB---_0RC1LB_1LD0LC_1LE0LB_0LG0RF_0RD1RF_0LA1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29081523). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=93437755041869 ops=29090090 p=12 *)
Lemma bsim_973_01 : halts (TM_from_str "1RB0RA_1LC1LF_1RA1LD_0LE1RE_1LB0LC_1LB1LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29090106). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=10145619651107 ops=29194090 p=12 *)
Lemma bsim_973_02 : ~ halts (TM_from_str "1RB1LD_1LC0RG_0LF1RD_0LC0LE_---1LB_1LG0LA_1RB0RG") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 29194106). vm_cast_no_check (eq_refl (Some false)). Qed.
