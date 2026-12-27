(* BSIM7_8013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49723236472 ops=23250773 p=12 *)
Lemma bsim_8013_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LF1LD_0LE0LA_0RA0RB_1LG0RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23250789). vm_cast_no_check (eq_refl (Some true)). Qed.
