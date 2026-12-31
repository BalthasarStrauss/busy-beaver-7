(* BSIM7_18029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29155564040 ops=21092913 p=12 *)
Lemma bsim_18029_00 : halts (TM_from_str "1RB0LE_0RC1RC_1RD0RG_1LA0LB_1RF1LE_0LD0RD_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092929). vm_cast_no_check (eq_refl (Some true)). Qed.
