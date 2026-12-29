(* BSIM7_12750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=232811641116 ops=37664801 p=4 *)
Lemma bsim_12750_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD0LC_1RF0LE_1LC0RD_0RB0RD_1LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 37664817). vm_cast_no_check (eq_refl (Some true)). Qed.
