(* BSIM7_592.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 592) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137444461212 ops=1347640 p=12 *)
Lemma bsim_592_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1LF_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347656). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137444461214 ops=1347641 p=12 *)
Lemma bsim_592_01 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0RD_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137444461210 ops=1347641 p=12 *)
Lemma bsim_592_02 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1RC_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347657). vm_cast_no_check (eq_refl (Some true)). Qed.
