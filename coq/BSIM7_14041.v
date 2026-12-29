(* BSIM7_14041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23030335528831 ops=20625772 p=12 *)
Lemma bsim_14041_00 : halts (TM_from_str "1RB0RA_1LC0RG_1RA0LD_1RE1LE_1LF---_0LC0LB_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20625788). vm_cast_no_check (eq_refl (Some true)). Qed.
