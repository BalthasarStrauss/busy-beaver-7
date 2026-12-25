(* BSIM7_424.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 424) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=248384537195 ops=90807563 p=12 *)
Lemma bsim_424_00 : halts (TM_from_str "1RB0LE_1LC1RA_0LD1RC_0RF0RE_1LC1LA_0RG0LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 90807579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=388519881149488 ops=98029434 p=12 *)
Lemma bsim_424_01 : halts (TM_from_str "1RB1LA_1RC1LC_1LD1RD_1LE0RD_1LF0LG_0LA0RE_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98029450). vm_cast_no_check (eq_refl (Some true)). Qed.
