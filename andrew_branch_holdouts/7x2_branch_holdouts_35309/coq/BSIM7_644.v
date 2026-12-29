(* BSIM7_644.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343367270 ops=1507562 p=12 *)
Lemma bsim_644_00 : halts (TM_from_str "1RB0RE_0RC0RA_1RD0LA_1LE1RB_0RG0LF_1LE0LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886800 ops=1507562 p=12 *)
Lemma bsim_644_01 : halts (TM_from_str "1RB0RE_0RC0RA_1RD0LA_1LE1RB_1RG0LF_1LE0LF_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342406330 ops=1507562 p=12 *)
Lemma bsim_644_02 : halts (TM_from_str "1RB0RE_0RC0RA_1RD0LA_1LE1RB_1RG0LF_1LE0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
