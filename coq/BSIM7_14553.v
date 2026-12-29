(* BSIM7_14553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32112784411038 ops=25339683 p=7 *)
Lemma bsim_14553_00 : halts (TM_from_str "1RB1RD_1LC1LB_0RA0LB_1RE0RC_0RF1RD_1RG0RC_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25339699). vm_cast_no_check (eq_refl (Some true)). Qed.
