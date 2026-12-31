(* BSIM7_16717.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16717) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115569002350766 ops=22859263 p=9 *)
Lemma bsim_16717_00 : halts (TM_from_str "1RB0RF_0RC1RC_1RD1RC_1LE0RA_1LB0LF_0RG1RD_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859279). vm_cast_no_check (eq_refl (Some true)). Qed.
