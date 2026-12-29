(* BSIM7_13704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29155564080 ops=21092913 p=12 *)
Lemma bsim_13704_00 : halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1LA0LB_1LD1LF_1RG1LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092929). vm_cast_no_check (eq_refl (Some true)). Qed.
