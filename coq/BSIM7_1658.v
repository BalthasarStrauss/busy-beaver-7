(* BSIM7_1658.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1658) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=124797723585258 ops=23227923 p=12 *)
Lemma bsim_1658_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RD1LB_0LC0RE_0RF0LC_1RC0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227939). vm_cast_no_check (eq_refl (Some true)). Qed.
