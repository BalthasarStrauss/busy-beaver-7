(* BSIM7_991.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25433524194811 ops=34619036 p=12 *)
Lemma bsim_991_00 : halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LA0RA_1LD1RD_0RE1RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34619052). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=130896733941649 ops=34666995 p=12 *)
Lemma bsim_991_01 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RF1RG_0RB0RB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34667011). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65395056415998 ops=34692780 p=10 *)
Lemma bsim_991_02 : halts (TM_from_str "1RB---_1LC1RF_1LD0LC_0RE0LE_1RA1RC_0RG0LG_0RB0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34692796). vm_cast_no_check (eq_refl (Some true)). Qed.
