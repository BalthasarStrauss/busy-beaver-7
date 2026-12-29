(* BSIM7_025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 25) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11279546575 ops=14334431 p=6 *)
Lemma bsim_025_00 : halts (TM_from_str "1RB---_0LC0LB_1RD1LC_1RF0RE_0RB1RB_0RG0LA_1LB1RB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 14334447). vm_cast_no_check (eq_refl (Some true)). Qed.
