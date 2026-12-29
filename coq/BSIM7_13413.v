(* BSIM7_13413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19064103213733 ops=33719431 p=12 *)
Lemma bsim_13413_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LG1LD_1LE0LF_1LA0RG_1RF0LA_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33719447). vm_cast_no_check (eq_refl (Some true)). Qed.
