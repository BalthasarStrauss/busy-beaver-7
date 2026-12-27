(* BSIM7_5106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13982163954392 ops=23259999 p=12 *)
Lemma bsim_5106_00 : halts (TM_from_str "1RB0RB_1RC1RA_1LD1RD_1LG1LE_0LF0RB_---1LG_1RB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23260015). vm_cast_no_check (eq_refl (Some true)). Qed.
