(* BSIM7_14599.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14599) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52533858285 ops=23996346 p=12 *)
Lemma bsim_14599_00 : halts (TM_from_str "1RB1RD_1LC0LD_---1RB_0RG1LE_1RF0LA_1LB1RE_1LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996362). vm_cast_no_check (eq_refl (Some true)). Qed.
