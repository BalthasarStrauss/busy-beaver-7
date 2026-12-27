(* BSIM7_10493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34232042502 ops=44701575 p=6 *)
Lemma bsim_10493_00 : halts (TM_from_str "1RB0LG_1LC0RG_1LG0LD_1RE1RC_0RF0RC_---0RB_1LD0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 44701591). vm_cast_no_check (eq_refl (Some true)). Qed.
