(* BSIM7_4962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=8440055388014 ops=70297984 p=8 *)
Lemma bsim_4962_00 : ~ halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_0LE1LD_1RA1RF_0LC1RG_1RC---") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 70298000). vm_cast_no_check (eq_refl (Some false)). Qed.
