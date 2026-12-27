(* BSIM7_10972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72485547483325 ops=46404745 p=12 *)
Lemma bsim_10972_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LF1RD_---0RE_1LC0RB_1RG0LB_1RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46404761). vm_cast_no_check (eq_refl (Some true)). Qed.
