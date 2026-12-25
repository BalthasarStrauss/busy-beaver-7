(* BSIM7_805.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72292655457 ops=26182038 p=12 *)
Lemma bsim_805_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1RG_1LG1LE_0LD1RF_1RA0RC_0LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26182054). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=60666294817 ops=26421946 p=12 *)
Lemma bsim_805_01 : halts (TM_from_str "1RB1LE_1RC---_1LD1LD_1LE1LC_1RF0RG_1RG0RE_0RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26421962). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29981802258145 ops=26469242 p=12 *)
Lemma bsim_805_02 : halts (TM_from_str "1RB0LG_1RC---_0RD1LG_1RE1RC_0RF0RG_1LB1RA_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26469258). vm_cast_no_check (eq_refl (Some true)). Qed.
