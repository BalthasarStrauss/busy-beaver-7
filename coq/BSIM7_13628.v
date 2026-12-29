(* BSIM7_13628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63530646707843 ops=22239439 p=12 *)
Lemma bsim_13628_00 : halts (TM_from_str "1RB1RG_1RC0LB_0RD1RE_1LD1LB_1RA0RF_0RB0RD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22239455). vm_cast_no_check (eq_refl (Some true)). Qed.
