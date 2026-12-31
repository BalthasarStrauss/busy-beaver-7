(* BSIM7_17783.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17783) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32935206861873 ops=24895573 p=12 *)
Lemma bsim_17783_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1LE1LB_1RF0LE_0RG0RG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24895589). vm_cast_no_check (eq_refl (Some true)). Qed.
