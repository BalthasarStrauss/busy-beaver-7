(* BSIM7_233.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41441880276 ops=20682326 p=12 *)
Lemma bsim_233_00 : halts (TM_from_str "1RB---_0RC0RB_0LD0LG_1RE1RG_1RF0LE_1LC1RD_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20682342). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13151134112039 ops=22135642 p=9 *)
Lemma bsim_233_01 : halts (TM_from_str "1RB0RF_1RC0LC_1LD1RE_1LB0LD_0RA1LF_0LD1RG_---0RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135658). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34968378348 ops=22236364 p=12 *)
Lemma bsim_233_02 : halts (TM_from_str "1RB0RC_1LC1RE_1LC0LD_1RE1LD_1RF0RG_1RB1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22236380). vm_cast_no_check (eq_refl (Some true)). Qed.
