(* BSIM7_382.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28728507161 ops=702935 p=12 *)
Lemma bsim_382_00 : halts (TM_from_str "1RB0RC_1LA1RB_0RF1RD_1LE1RA_0LC0LE_0RB1RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 702951). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26204462802 ops=704665 p=12 *)
Lemma bsim_382_01 : halts (TM_from_str "1RB1RE_1LC---_1LD0LD_1RE1LC_1RF0RG_0LB1RC_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 704681). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26204462802 ops=704665 p=12 *)
Lemma bsim_382_02 : halts (TM_from_str "1RB1RE_1LC---_1LD0LD_1RE1LC_1RF0RG_1LB1RC_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 704681). vm_cast_no_check (eq_refl (Some true)). Qed.
