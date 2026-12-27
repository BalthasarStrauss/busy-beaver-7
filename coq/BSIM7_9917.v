(* BSIM7_9917.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9917) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117281215132220 ops=43339089 p=12 *)
Lemma bsim_9917_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RE0LD_0RE1RA_1LB0RF_1RD0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43339105). vm_cast_no_check (eq_refl (Some true)). Qed.
