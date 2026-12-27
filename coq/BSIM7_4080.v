(* BSIM7_4080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47801835951111 ops=29630819 p=12 *)
Lemma bsim_4080_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_---1LE_0LF1LF_0LG1RC_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29630835). vm_cast_no_check (eq_refl (Some true)). Qed.
