(* BSIM7_14812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32819449280938 ops=25970063 p=12 *)
Lemma bsim_14812_00 : halts (TM_from_str "1RB1RC_0RC1RE_1LD0RG_0LE0LD_0RA0RF_0LC---_0LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25970079). vm_cast_no_check (eq_refl (Some true)). Qed.
