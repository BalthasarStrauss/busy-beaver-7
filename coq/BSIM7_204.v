(* BSIM7_204.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155126424661 ops=49308939 p=12 *)
Lemma bsim_204_00 : halts (TM_from_str "1RB1RE_1LC0LF_1LD0LB_0RA1LG_1RA1RD_1LC0RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 49308955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57468443891434 ops=50583343 p=12 *)
Lemma bsim_204_01 : halts (TM_from_str "1RB0RC_0RC0RF_0LD1RA_1LE0RE_0LA1LE_1RG0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 50583359). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=596355730614633 ops=67453023 p=12 *)
Lemma bsim_204_02 : halts (TM_from_str "1RB1LF_1RC1RE_1LD0LG_0LE1LE_1LA0RE_1LC0LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67453039). vm_cast_no_check (eq_refl (Some true)). Qed.
