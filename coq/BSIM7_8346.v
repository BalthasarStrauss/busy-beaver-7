(* BSIM7_8346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32624461971339 ops=39153379 p=12 *)
Lemma bsim_8346_00 : halts (TM_from_str "1RB1RD_0RC1RC_1RD1RB_1LE0LC_1RA1LF_1LG0LE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39153395). vm_cast_no_check (eq_refl (Some true)). Qed.
