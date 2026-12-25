(* BSIM7_674.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 674) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50370077983664 ops=21400683 p=7 *)
Lemma bsim_674_00 : halts (TM_from_str "1RB---_1RC1RE_0RD0LF_1RE0RG_1LC0RF_0LB0LC_1RB0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21400699). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35184531479396 ops=21561513 p=12 *)
Lemma bsim_674_01 : halts (TM_from_str "1RB1RG_1RC0RA_1LD0RB_1RC0LE_1LD0LF_0LB0RB_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21561529). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19012999171748 ops=22022949 p=12 *)
Lemma bsim_674_02 : halts (TM_from_str "1RB0RE_0RC1RA_0LD0RF_1LE1LD_1RB0LD_0RC1RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22022965). vm_cast_no_check (eq_refl (Some true)). Qed.
