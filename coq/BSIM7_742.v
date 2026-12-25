(* BSIM7_742.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 742) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89392093975635 ops=30718266 p=12 *)
Lemma bsim_742_00 : halts (TM_from_str "1RB0RA_0LC0RG_1RG1LD_1RE0LF_1LC1RF_1LF0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718282). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=8016884148492 ops=30784671 p=8 *)
Lemma bsim_742_01 : halts (TM_from_str "1RB1RD_1LC1RF_1LD0LC_1RE0LC_1LG0RA_0RC---_0LF0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30784687). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19147089623126 ops=30800084 p=8 *)
Lemma bsim_742_02 : halts (TM_from_str "1RB1LE_1LC0RG_1RD0LB_1RF0LA_0LC---_0LC1RA_1RB0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30800100). vm_cast_no_check (eq_refl (Some true)). Qed.
