(* BSIM7_10413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=375017550382962 ops=44463596 p=12 *)
Lemma bsim_10413_00 : halts (TM_from_str "1RB0RA_1LC1LB_1RE1LD_0LC0LF_0RD0RA_1LB1LG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44463612). vm_cast_no_check (eq_refl (Some true)). Qed.
