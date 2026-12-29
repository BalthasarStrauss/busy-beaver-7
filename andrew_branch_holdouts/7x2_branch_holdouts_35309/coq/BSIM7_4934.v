(* BSIM7_4934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698629638287 ops=68814841 p=12 *)
Lemma bsim_4934_00 : halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---1LA_1RF0LE_1RG0RD_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814857). vm_cast_no_check (eq_refl (Some true)). Qed.
