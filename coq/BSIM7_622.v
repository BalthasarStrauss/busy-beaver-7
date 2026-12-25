(* BSIM7_622.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287010040727 ops=70360615 p=12 *)
Lemma bsim_622_00 : halts (TM_from_str "1RB1LA_0RC1RE_1LC1RD_0RG1LB_0RA1LF_0LA0LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70360631). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=222613940694 ops=70363454 p=12 *)
Lemma bsim_622_01 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RE_0LE1LD_0RB0LA_---0LG_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70363470). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=196133278226 ops=70363496 p=12 *)
Lemma bsim_622_02 : halts (TM_from_str "1RB1LF_0RC0RA_1LD0RA_1LE1LG_1LF1LD_1RD1RB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70363512). vm_cast_no_check (eq_refl (Some true)). Qed.
