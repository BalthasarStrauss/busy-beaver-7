(* BSIM7_873.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135154301623779 ops=25412319 p=12 *)
Lemma bsim_873_00 : halts (TM_from_str "1RB0LA_1LC---_1RA1LD_1RE0RG_1LA0RF_0RA0RD_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25412335). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22293682248 ops=25446187 p=6 *)
Lemma bsim_873_01 : halts (TM_from_str "1RB0LF_0LC1RD_1RG1LA_0RE0RG_1LB1RA_0RE0LC_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25446203). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34543264081065 ops=25553620 p=12 *)
Lemma bsim_873_02 : halts (TM_from_str "1RB---_0LC0LD_1RE1LD_1LB0LA_0RF0RG_0LD1RG_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25553636). vm_cast_no_check (eq_refl (Some true)). Qed.
