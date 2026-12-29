(* BSIM7_12856.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=362600136594528 ops=30767686 p=12 *)
Lemma bsim_12856_00 : halts (TM_from_str "1RB0RD_0RC1RE_1RD0LC_1LB0RG_---1RF_1LG1LC_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30767702). vm_cast_no_check (eq_refl (Some true)). Qed.
