(* BSIM7_6413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618478029549 ops=24575358 p=8 *)
Lemma bsim_6413_00 : halts (TM_from_str "1RB1RG_1RC0RA_0LD1RA_1RD1LE_1LF0LE_0RB0LC_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24575374). vm_cast_no_check (eq_refl (Some true)). Qed.
