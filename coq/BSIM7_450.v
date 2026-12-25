(* BSIM7_450.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891139061271 ops=25216847 p=12 *)
Lemma bsim_450_00 : halts (TM_from_str "1RB---_1LB0RC_0RF1RD_0LE0LC_1LG1LF_0LG1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=159390154087996 ops=29030594 p=12 *)
Lemma bsim_450_01 : halts (TM_from_str "1RB0RE_1LC1RG_1RA0LD_1RE0LB_1LF1RD_0RC1RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29030610). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=3277765830510 ops=29928480 p=8 *)
Lemma bsim_450_02 : halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RE0LB_0RB0RD_1RG---_1LA1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29928496). vm_cast_no_check (eq_refl (Some true)). Qed.
