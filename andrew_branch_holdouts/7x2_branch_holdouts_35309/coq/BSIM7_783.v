(* BSIM7_783.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718803 ops=1526277 p=12 *)
Lemma bsim_783_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718805 ops=1526277 p=12 *)
Lemma bsim_783_01 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684492275 ops=1526277 p=12 *)
Lemma bsim_783_02 : halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1RE0LD_0RF1RC_0LB1RA_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
