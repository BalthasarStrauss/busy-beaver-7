(* BSIM7_3851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45608689346 ops=33706981 p=12 *)
Lemma bsim_3851_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_0LC1LF_1LG0RG_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33706997). vm_cast_no_check (eq_refl (Some true)). Qed.
