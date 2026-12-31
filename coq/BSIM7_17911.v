(* BSIM7_17911.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17911) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57989550830 ops=22234118 p=12 *)
Lemma bsim_17911_00 : halts (TM_from_str "1RB0RG_1LC1RF_0RD1LB_---1RE_0RA1RD_0RC0RA_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22234134). vm_cast_no_check (eq_refl (Some true)). Qed.
