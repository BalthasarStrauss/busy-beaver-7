(* BSIM7_651.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123123582134 ops=1507562 p=12 *)
Lemma bsim_651_00 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123582132 ops=1507562 p=12 *)
Lemma bsim_651_01 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123582132 ops=1507562 p=12 *)
Lemma bsim_651_02 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
