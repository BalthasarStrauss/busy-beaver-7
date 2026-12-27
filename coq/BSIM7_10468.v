(* BSIM7_10468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2413856648206 ops=44635016 p=7 *)
Lemma bsim_10468_00 : halts (TM_from_str "1RB1RD_1LC---_1LF0LD_1RE0LD_1RC0RF_1RG0LA_0RE0RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 44635032). vm_cast_no_check (eq_refl (Some true)). Qed.
