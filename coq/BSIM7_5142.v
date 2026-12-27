(* BSIM7_5142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20530688666089 ops=27542678 p=12 *)
Lemma bsim_5142_00 : halts (TM_from_str "1RB0RG_0RC1RB_0RD1RB_1LE0LD_1LD1LF_1RA0LD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27542694). vm_cast_no_check (eq_refl (Some true)). Qed.
