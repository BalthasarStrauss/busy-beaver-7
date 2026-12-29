(* BSIM7_2769.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2769) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16677366922 ops=22945685 p=12 *)
Lemma bsim_2769_00 : halts (TM_from_str "1RB1LA_1RC0RG_1RD1RB_1RE---_1LF0LA_1LC0LG_1LE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22945701). vm_cast_no_check (eq_refl (Some true)). Qed.
