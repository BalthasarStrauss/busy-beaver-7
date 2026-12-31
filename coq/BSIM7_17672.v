(* BSIM7_17672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038783408014 ops=24863312 p=12 *)
Lemma bsim_17672_00 : halts (TM_from_str "1RB0RA_0LC0RD_1RA1LB_1RB1LE_1LF---_1LD1LG_0LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24863328). vm_cast_no_check (eq_refl (Some true)). Qed.
