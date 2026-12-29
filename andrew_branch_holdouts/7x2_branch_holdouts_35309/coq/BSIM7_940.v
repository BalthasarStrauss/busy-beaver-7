(* BSIM7_940.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92347210994 ops=1632992 p=12 *)
Lemma bsim_940_00 : halts (TM_from_str "1RB1LF_0RC---_0LD1RG_1LE1LA_0LA0RA_1LE1LC_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123129187553 ops=1632992 p=12 *)
Lemma bsim_940_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA0RA_0RG1LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92347210993 ops=1632992 p=12 *)
Lemma bsim_940_02 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1RB_1LE1LG_0LA0RA_1LE1LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.
