(* BSIM7_9567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16012010995051 ops=20094893 p=7 *)
Lemma bsim_9567_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1RE1LG_1RF---_1LE1LD_1LA1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20094909). vm_cast_no_check (eq_refl (Some true)). Qed.
