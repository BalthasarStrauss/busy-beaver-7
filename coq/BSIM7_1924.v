(* BSIM7_1924.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1924) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158329737316677 ops=27812245 p=12 *)
Lemma bsim_1924_00 : halts (TM_from_str "1RB0RF_1LC1RB_---0RD_0RE1RD_1LF0RB_1LG0LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27812261). vm_cast_no_check (eq_refl (Some true)). Qed.
