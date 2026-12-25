(* BSIM7_522.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54201594585 ops=26166416 p=12 *)
Lemma bsim_522_00 : halts (TM_from_str "1RB0LE_1RC1LF_1LD1RA_0RE1LD_0RF1LA_1RG1RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54195125865 ops=26166416 p=12 *)
Lemma bsim_522_01 : halts (TM_from_str "1RB0LE_1RC1RA_1LD0RF_1RB1LD_0RB1LF_0RG1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72240722629 ops=26166416 p=12 *)
Lemma bsim_522_02 : halts (TM_from_str "1RB0LF_1LC1LG_1LD1RC_1RE1LD_---1RA_0RG1LA_1RG0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
