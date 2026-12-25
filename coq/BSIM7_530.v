(* BSIM7_530.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 530) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61311695920 ops=26187905 p=12 *)
Lemma bsim_530_00 : halts (TM_from_str "1RB1LF_0RC1LD_1RD1LC_1LB1RE_0RG0RA_0LA0LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26187921). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45769226665 ops=26252126 p=12 *)
Lemma bsim_530_01 : halts (TM_from_str "1RB1RG_1RC1RE_1LD1RE_---0LC_1LF0RB_1RA1LE_1LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26252142). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61533147369 ops=26317103 p=12 *)
Lemma bsim_530_02 : halts (TM_from_str "1RB0RE_1LC1RA_---1RD_0RC1LB_1LE1LF_0LG1LF_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26317119). vm_cast_no_check (eq_refl (Some true)). Qed.
