(* BSIM7_7806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3906316071999413 ops=480352361 p=12 *)
Lemma bsim_7806_00 : halts (TM_from_str "1RB1LF_1RC0LA_1RD0RB_1LE0RC_0LA0LD_1RE1LG_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 480352377). vm_cast_no_check (eq_refl (Some true)). Qed.
