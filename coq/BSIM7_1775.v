(* BSIM7_1775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60017365906 ops=26084987 p=12 *)
Lemma bsim_1775_00 : halts (TM_from_str "1RB1LB_1LC0LG_0LF0RD_1LA0LE_1RC1RF_0RE1LD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26085003). vm_cast_no_check (eq_refl (Some true)). Qed.
