(* BSIM7_775.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140665286755382 ops=40857192 p=7 *)
Lemma bsim_775_00 : halts (TM_from_str "1RB0RE_0LC0RG_0LF1RD_1LE---_0RA0LC_1RE0LE_0RC0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40857208). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4005591465153 ops=41000056 p=12 *)
Lemma bsim_775_01 : halts (TM_from_str "1RB1LF_0RC---_0RD1RE_1RE0LG_1RF0RD_1LD0RA_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41000072). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=129746933734 ops=41230735 p=12 *)
Lemma bsim_775_02 : halts (TM_from_str "1RB1RE_1LC1LA_0RA0LD_1LC0LG_1LF0RA_1RG0LE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41230751). vm_cast_no_check (eq_refl (Some true)). Qed.
