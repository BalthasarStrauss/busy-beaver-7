(* BSIM7_790.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718792 ops=1526278 p=12 *)
Lemma bsim_790_00 : halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RE1LG_1RA1RE_---1LA_0LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684492423 ops=1526278 p=12 *)
Lemma bsim_790_01 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE---_0LB1RA_1LD0RG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597861 ops=1526278 p=12 *)
Lemma bsim_790_02 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_0RE---_0LB1RA_1RA0RG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526294). vm_cast_no_check (eq_refl (Some true)). Qed.
