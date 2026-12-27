(* BSIM7_9382.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9382) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1403262525849 ops=42142430 p=8 *)
Lemma bsim_9382_00 : halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_1RE1LB_1RF0RA_0LC0RG_---0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 42142446). vm_cast_no_check (eq_refl (Some true)). Qed.
