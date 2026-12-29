(* BSIM7_733.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124062586 ops=1507565 p=12 *)
Lemma bsim_733_00 : halts (TM_from_str "1RB1RD_1RC---_0LD1RA_1LG1RE_0RF0RB_1RD0LB_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122941500 ops=1507565 p=12 *)
Lemma bsim_733_01 : halts (TM_from_str "1RB1RE_1RC---_0RD1RA_1RE0LB_1LF1RG_0LA0LF_0RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996280 ops=1507566 p=12 *)
Lemma bsim_733_02 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC0LG_1RA1LB_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507582). vm_cast_no_check (eq_refl (Some true)). Qed.
