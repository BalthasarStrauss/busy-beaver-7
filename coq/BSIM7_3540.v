(* BSIM7_3540.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3540) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3277760043416 ops=29928480 p=8 *)
Lemma bsim_3540_00 : halts (TM_from_str "1RB0RD_1LC0RF_1LD0LC_1RE0LB_0RB0RD_1RG---_0RD1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29928496). vm_cast_no_check (eq_refl (Some true)). Qed.
