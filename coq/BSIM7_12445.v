(* BSIM7_12445.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12445) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32726507954217 ops=22340414 p=12 *)
Lemma bsim_12445_00 : halts (TM_from_str "1RB1RG_0LC1RD_1RE1LD_1LC0LD_0RA1RF_1RE1RF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22340430). vm_cast_no_check (eq_refl (Some true)). Qed.
