(* BSIM7_8365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=359625866760108 ops=39295385 p=10 *)
Lemma bsim_8365_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LE0RD_1RD1LB_1LF0LC_0RA1LG_---1RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39295401). vm_cast_no_check (eq_refl (Some true)). Qed.
