(* BSIM7_920.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15590883754812 ops=23067702 p=12 *)
Lemma bsim_920_00 : halts (TM_from_str "1RB0RA_0LC1RA_1LE0RD_1LB0LC_1RA0LF_0LE1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23067718). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=87961370646000 ops=23069038 p=9 *)
Lemma bsim_920_01 : halts (TM_from_str "1RB0RE_1RC0RD_0LD0RG_1LE1LD_1RF1LB_---0RA_0RD1LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23069054). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36590436791 ops=23227628 p=12 *)
Lemma bsim_920_02 : halts (TM_from_str "1RB0RG_1LC1RA_1RA0LD_1LE1RF_0LC1RF_0RD1LC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
