(* BSIM7_598.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211182342552 ops=57332468 p=12 *)
Lemma bsim_598_00 : halts (TM_from_str "1RB0LF_1LC1LB_0RG0LD_0RE1LC_1RA0RF_1RC1RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57332484). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96332164822 ops=57351408 p=12 *)
Lemma bsim_598_01 : halts (TM_from_str "1RB0RF_1LC0RF_---1LD_1LE0LG_1RA1LC_1RE1RF_1RA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57351424). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=211236770065 ops=57359915 p=12 *)
Lemma bsim_598_02 : halts (TM_from_str "1RB0LF_1LC1LB_1LD0LD_0RE1LC_1RA0RF_0RG1RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57359931). vm_cast_no_check (eq_refl (Some true)). Qed.
