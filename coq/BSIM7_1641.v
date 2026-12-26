(* BSIM7_1641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67053637535345 ops=22000223 p=7 *)
Lemma bsim_1641_00 : halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1RA0LA_0RC1LD_0RB1RB_0LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22000239). vm_cast_no_check (eq_refl (Some true)). Qed.
