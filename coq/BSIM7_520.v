(* BSIM7_520.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36123735060 ops=26164533 p=12 *)
Lemma bsim_520_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_1RD1RA_1RF1LA_0RG1RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36130216127 ops=26164534 p=12 *)
Lemma bsim_520_01 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RE0LD_1RF1LA_0RG0LE_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=36130220209 ops=26164534 p=12 *)
Lemma bsim_520_02 : halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0RE0LD_1RF1LA_0RG1LB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164550). vm_cast_no_check (eq_refl (Some true)). Qed.
