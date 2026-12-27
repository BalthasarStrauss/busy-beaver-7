(* BSIM7_4753.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4753) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40504830107 ops=20753773 p=12 *)
Lemma bsim_4753_00 : halts (TM_from_str "1RB1RG_1RC1RF_1RD0RB_1LE1LG_0LA1LE_---1RE_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20753789). vm_cast_no_check (eq_refl (Some true)). Qed.
