(* BSIM7_347.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63888876198890 ops=20122919 p=12 *)
Lemma bsim_347_00 : halts (TM_from_str "1RB1LF_0RC1RG_1LD1RA_0RE0LD_1LF1RE_1LD0RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35572081707 ops=21230946 p=12 *)
Lemma bsim_347_01 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0LA_0LC0RD_1RF---_0RB1RG_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21230962). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=70139849043 ops=30218043 p=12 *)
Lemma bsim_347_02 : halts (TM_from_str "1RB1LC_1LC0LF_1RF1LD_0LE1RA_1RF1RE_1LG0RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30218059). vm_cast_no_check (eq_refl (Some true)). Qed.
