(* BSIM7_311.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1273264349487 ops=95846114 p=12 *)
Lemma bsim_311_00 : halts (TM_from_str "1RB1LB_1RC1LG_0RD1LE_1LD0RE_0LF0RC_0LA---_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95846130). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=308890377659 ops=96773570 p=12 *)
Lemma bsim_311_01 : halts (TM_from_str "1RB1RD_0LC1RA_1LF1LA_---1RE_0RF1LG_1RG1RE_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96773586). vm_cast_no_check (eq_refl (Some true)). Qed.
