(* BSIM7_712.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184683050988 ops=1507563 p=12 *)
Lemma bsim_712_00 : halts (TM_from_str "1RB1RC_0LC0RE_1LG1RD_1LE0RA_---1RF_1LD1RF_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184683050989 ops=1507563 p=12 *)
Lemma bsim_712_01 : halts (TM_from_str "1RB1RC_0LC0RE_1LG1RD_1LE0RA_1LF1RE_---0RA_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675961 ops=1507563 p=12 *)
Lemma bsim_712_02 : halts (TM_from_str "1RB1RC_0LC0RE_1LG1RD_1RE0RA_1LF1RE_---0RA_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
