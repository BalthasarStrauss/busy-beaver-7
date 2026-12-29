(* BSIM7_717.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903797048 ops=1507563 p=12 *)
Lemma bsim_717_00 : halts (TM_from_str "1RB1RE_1LC0RC_---1RD_1LF0LE_1LG1RF_1RD0RA_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682570509 ops=1507563 p=12 *)
Lemma bsim_717_01 : halts (TM_from_str "1RB1RE_1LC0RC_1LD1RC_---0RA_1LF1RG_0LA0LF_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675961 ops=1507563 p=12 *)
Lemma bsim_717_02 : halts (TM_from_str "1RB1RE_1LC0RC_1LD1RC_---0RA_1LF1RG_0LA0LF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
