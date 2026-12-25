(* BSIM7_1413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84958262827199 ops=21547312 p=8 *)
Lemma bsim_1413_00 : halts (TM_from_str "1RB1LE_0RC1RD_1LA1RC_1LC0RG_1LF0LA_1RD1LC_---0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21547328). vm_cast_no_check (eq_refl (Some true)). Qed.
