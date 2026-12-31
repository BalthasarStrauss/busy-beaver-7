(* BSIM7_18611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68394877899464 ops=23883002 p=12 *)
Lemma bsim_18611_00 : halts (TM_from_str "1RB1RG_1LC0RA_1RD0LC_0RE1RA_0LB1RF_0RD1LD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23883018). vm_cast_no_check (eq_refl (Some true)). Qed.
