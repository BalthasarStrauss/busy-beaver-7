(* BSIM7_18812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90610556996 ops=24957236 p=12 *)
Lemma bsim_18812_00 : halts (TM_from_str "1RB1LD_1RC1RA_0RD0RB_1LE1RG_0LF1LA_0RB1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24957252). vm_cast_no_check (eq_refl (Some true)). Qed.
