(* BSIM7_9699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97857430128249 ops=35167723 p=6 *)
Lemma bsim_9699_00 : halts (TM_from_str "1RB0LF_0RC1RG_1LD0RB_0RE---_1RA1LF_0LE0LF_0RF0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35167739). vm_cast_no_check (eq_refl (Some true)). Qed.
