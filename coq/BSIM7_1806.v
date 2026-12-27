(* BSIM7_1806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233320544571969 ops=26340450 p=12 *)
Lemma bsim_1806_00 : halts (TM_from_str "1RB---_1LC0RB_1RD0LC_1LE0RF_1RA0LB_0RG1LB_0LG1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26340466). vm_cast_no_check (eq_refl (Some true)). Qed.
