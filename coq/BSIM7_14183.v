(* BSIM7_14183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17983213778 ops=24314850 p=6 *)
Lemma bsim_14183_00 : halts (TM_from_str "1RB0RG_1LC1RG_1LD0LD_0LE0LG_0LF1LG_1LA---_0RA0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 24314866). vm_cast_no_check (eq_refl (Some true)). Qed.
