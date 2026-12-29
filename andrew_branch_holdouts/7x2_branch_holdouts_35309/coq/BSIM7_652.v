(* BSIM7_652.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123123582130 ops=1507562 p=12 *)
Lemma bsim_652_00 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123582128 ops=1507562 p=12 *)
Lemma bsim_652_01 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_0RE0RA_1RC0LA_0LA0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184683050964 ops=1507562 p=12 *)
Lemma bsim_652_02 : halts (TM_from_str "1RB1RC_0LC1RG_1LF1RD_1LE0RA_1LD1RE_0LA0LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
