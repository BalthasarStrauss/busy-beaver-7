(* BSIM7_14427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14535468292559 ops=21478375 p=9 *)
Lemma bsim_14427_00 : halts (TM_from_str "1RB---_1LC1RA_0LB0RD_0RC1RE_1RF0LF_1LG1RC_1LE0LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21478391). vm_cast_no_check (eq_refl (Some true)). Qed.
