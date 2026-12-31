(* BSIM7_17637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=764224344723 ops=21882198 p=8 *)
Lemma bsim_17637_00 : halts (TM_from_str "1RB0LC_1RC0RB_1LD1RE_0LG0LC_0LF0LE_---0RA_0LA1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21882214). vm_cast_no_check (eq_refl (Some true)). Qed.
