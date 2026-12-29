(* BSIM7_12545.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12545) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1456008281818 ops=35232810 p=8 *)
Lemma bsim_12545_00 : halts (TM_from_str "1RB1RG_1LC0RD_0LD0LB_1RE0LB_1RF0RA_1LC0RA_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 35232826). vm_cast_no_check (eq_refl (Some true)). Qed.
