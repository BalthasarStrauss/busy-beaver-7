(* BSIM7_8974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131972635714213 ops=41262348 p=12 *)
Lemma bsim_8974_00 : halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1RE0LF_0RG0RF_1RA0RG_1LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41262364). vm_cast_no_check (eq_refl (Some true)). Qed.
