(* BSIM7_6901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50304490175491 ops=33847972 p=12 *)
Lemma bsim_6901_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB1RD_1LF0RC_---1LG_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33847988). vm_cast_no_check (eq_refl (Some true)). Qed.
