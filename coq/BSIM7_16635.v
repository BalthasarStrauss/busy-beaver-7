(* BSIM7_16635.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3368031148399 ops=22533845 p=8 *)
Lemma bsim_16635_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0RG_1LG---_0LG0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22533861). vm_cast_no_check (eq_refl (Some true)). Qed.
