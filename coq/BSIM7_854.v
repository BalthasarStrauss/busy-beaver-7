(* BSIM7_854.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=929777110384 ops=47350451 p=8 *)
Lemma bsim_854_00 : halts (TM_from_str "1RB0RA_0LC0RA_1LD1LC_0LE0LG_1LF1RE_1LA1LC_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47350467). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=172839564707846 ops=47441699 p=7 *)
Lemma bsim_854_01 : halts (TM_from_str "1RB0RC_1RC0RE_1LD1RA_1LF0RE_0LG1LC_1RA0LE_---1LB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 47441715). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=207407498047165 ops=47441702 p=7 *)
Lemma bsim_854_02 : halts (TM_from_str "1RB0LG_1RC0RD_1RD0RG_1LE1RB_1LA1RF_---1LC_0LF1LD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 47441718). vm_cast_no_check (eq_refl (Some true)). Qed.
