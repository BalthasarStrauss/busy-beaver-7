(* BSIM7_9725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83844636826735 ops=41875608 p=12 *)
Lemma bsim_9725_00 : halts (TM_from_str "1RB0RG_0RC---_0LD1LF_1LE0LE_1RC1LD_1RA0RC_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41875624). vm_cast_no_check (eq_refl (Some true)). Qed.
