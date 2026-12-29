(* BSIM7_12807.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12807) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28038783408014 ops=24863312 p=12 *)
Lemma bsim_12807_00 : halts (TM_from_str "1RB1LE_0LC0RA_1RD1LB_1RB0RD_1LF---_1LA1LG_0LC1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24863328). vm_cast_no_check (eq_refl (Some true)). Qed.
