(* BSIM7_623.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 623) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=223292475610 ops=70515900 p=12 *)
Lemma bsim_623_00 : halts (TM_from_str "1RB0LD_1RC1RF_1RD1LD_1LE1LA_1RG0LF_1RB1RD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70515916). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=223292481878 ops=70517023 p=12 *)
Lemma bsim_623_01 : halts (TM_from_str "1RB1RC_1LA1LD_1RA1RD_1LE1LF_1RG0LC_1RA0LD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70517039). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=223292475544 ops=70517023 p=12 *)
Lemma bsim_623_02 : halts (TM_from_str "1RB1RE_1RC1LC_1LD1LF_1RG0LE_1RA1RC_1RA0LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70517039). vm_cast_no_check (eq_refl (Some true)). Qed.
