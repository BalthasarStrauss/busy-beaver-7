(* BSIM7_774.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55659788914429 ops=40496489 p=8 *)
Lemma bsim_774_00 : halts (TM_from_str "1RB1LE_1LC1RG_1RE1LD_0LC1RF_0RF0RA_---1LC_1RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77808915317526 ops=40504006 p=7 *)
Lemma bsim_774_01 : halts (TM_from_str "1RB0LC_1LC1RD_1LA0LC_0RE1RA_1RG1LF_0LD---_0RA1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40504022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=233296573591820 ops=40548055 p=12 *)
Lemma bsim_774_02 : halts (TM_from_str "1RB0RF_0LC1LG_0LA1RD_0RE1RA_1RC0RE_1LA---_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40548071). vm_cast_no_check (eq_refl (Some true)). Qed.
