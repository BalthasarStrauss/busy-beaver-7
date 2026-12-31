(* BSIM7_17431.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32499421551660 ops=24416733 p=12 *)
Lemma bsim_17431_00 : halts (TM_from_str "1RB0LE_1LC0RA_1LD0LB_0RB1LF_1RD0LA_0LD0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24416749). vm_cast_no_check (eq_refl (Some true)). Qed.
