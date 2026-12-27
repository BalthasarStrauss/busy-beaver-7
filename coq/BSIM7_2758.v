(* BSIM7_2758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77251580029790 ops=31842980 p=12 *)
Lemma bsim_2758_00 : halts (TM_from_str "1RB---_1RC0LB_1LD0RC_0LE1LB_0RF1RG_0LF1RA_0RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31842996). vm_cast_no_check (eq_refl (Some true)). Qed.
