(* BSIM7_1059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=793198383076 ops=95437306 p=12 *)
Lemma bsim_1059_00 : halts (TM_from_str "1RB---_1LC1RE_1LD1LB_0RB0RC_1RG0RF_1LA0LG_1LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 95437322). vm_cast_no_check (eq_refl (Some true)). Qed.
