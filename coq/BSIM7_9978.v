(* BSIM7_9978.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14956018187170 ops=43669218 p=12 *)
Lemma bsim_9978_00 : halts (TM_from_str "1RB0RF_1LC0LE_1RD0LB_1RA0RC_1LD1LB_1RG---_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43669234). vm_cast_no_check (eq_refl (Some true)). Qed.
