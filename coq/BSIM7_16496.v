(* BSIM7_16496.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16496) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37432388950323 ops=22022118 p=12 *)
Lemma bsim_16496_00 : halts (TM_from_str "1RB1LG_1RC0LE_0RD1RA_1RE1RG_1LF0LA_---1LE_1RC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22022134). vm_cast_no_check (eq_refl (Some true)). Qed.
