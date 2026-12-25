(* BSIM7_703.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206158442080 ops=34078934 p=12 *)
Lemma bsim_703_00 : halts (TM_from_str "1RB1LC_0LA1RE_0LD1LA_1LA---_0RF0RB_0RG0RE_1LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34078950). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=549755826557 ops=34078935 p=12 *)
Lemma bsim_703_01 : halts (TM_from_str "1RB---_0RC0RD_1RD1LC_0LC0RE_0RF1LA_0RG1LA_1LG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34078951). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=95607082646801 ops=34103007 p=7 *)
Lemma bsim_703_02 : halts (TM_from_str "1RB0LC_0RC1RD_0LD1LG_0RE1LF_0LF0LB_1LA0RF_0RD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
