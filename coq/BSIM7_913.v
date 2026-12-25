(* BSIM7_913.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27865589334344 ops=21082872 p=12 *)
Lemma bsim_913_00 : halts (TM_from_str "1RB0RA_0LC1LF_1LE0RD_1LB---_0LF0LG_1LA1RA_0RD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21082888). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=39947948888 ops=21218910 p=12 *)
Lemma bsim_913_01 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1LC0LE_1LA1RC_1RG1LF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21218926). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54975668771377 ops=21309817 p=10 *)
Lemma bsim_913_02 : halts (TM_from_str "1RB0RD_1LC0RC_0RE0LD_1RA0LF_1RD1RG_1LD0LD_0LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21309833). vm_cast_no_check (eq_refl (Some true)). Qed.
