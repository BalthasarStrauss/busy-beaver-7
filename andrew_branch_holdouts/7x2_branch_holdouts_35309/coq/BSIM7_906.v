(* BSIM7_906.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718933 ops=1547613 p=12 *)
Lemma bsim_906_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD0RG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718910 ops=1547613 p=12 *)
Lemma bsim_906_01 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_0LD0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153906199390 ops=1547613 p=12 *)
Lemma bsim_906_02 : halts (TM_from_str "1RB0RC_1LA0LD_1RF1RD_1LE1RA_0LC0LE_1LG0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.
