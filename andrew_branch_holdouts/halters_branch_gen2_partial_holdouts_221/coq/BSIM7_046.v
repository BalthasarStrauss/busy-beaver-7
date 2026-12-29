(* BSIM7_046.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 46) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905398577 ops=1507573 p=12 *)
Lemma bsim_046_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905398579 ops=1507573 p=12 *)
Lemma bsim_046_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905398575 ops=1507573 p=12 *)
Lemma bsim_046_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.
