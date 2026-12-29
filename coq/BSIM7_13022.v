(* BSIM7_13022.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13022) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20879111510580 ops=28102616 p=12 *)
Lemma bsim_13022_00 : halts (TM_from_str "1RB---_1LC0RE_1RF1LD_0LE1LB_1LF1LG_0RD0RG_0RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28102632). vm_cast_no_check (eq_refl (Some true)). Qed.
