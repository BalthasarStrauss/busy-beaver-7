(* BSIM7_12456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18655371425502 ops=23607680 p=12 *)
Lemma bsim_12456_00 : halts (TM_from_str "1RB1RG_1LC0RA_1RD0LC_0RE1RA_0LB1RF_0RD0RE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23607696). vm_cast_no_check (eq_refl (Some true)). Qed.
