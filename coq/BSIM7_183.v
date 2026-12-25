(* BSIM7_183.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3631278985091 ops=67113494 p=12 *)
Lemma bsim_183_00 : halts (TM_from_str "1RB1LD_0LC1RB_1RE0RD_1RC1LG_1LF0LB_1LA0LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67113510). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=397118175968688 ops=71245601 p=12 *)
Lemma bsim_183_01 : halts (TM_from_str "1RB0RA_1LC0RF_1RE0LD_1LC0LE_1LG0RA_1RA1LC_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71245617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=682518845491780 ops=72315621 p=12 *)
Lemma bsim_183_02 : halts (TM_from_str "1RB1RE_1RC0RB_0RD1RA_1RE0RG_1LF0LC_0LA0LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72315637). vm_cast_no_check (eq_refl (Some true)). Qed.
