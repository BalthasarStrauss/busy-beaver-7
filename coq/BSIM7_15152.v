(* BSIM7_15152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301557134113 ops=24826835 p=12 *)
Lemma bsim_15152_00 : halts (TM_from_str "1RB0RF_1RC0LF_0RD0LD_1RE0RA_1LB0RG_1LB0LE_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
