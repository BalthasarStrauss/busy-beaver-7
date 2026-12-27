(* BSIM7_7360.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7360) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553065935437 ops=21004799 p=12 *)
Lemma bsim_7360_00 : halts (TM_from_str "1RB---_1LC1RE_0LB1LD_0LE1LC_1RF1RE_0RB1RG_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21004815). vm_cast_no_check (eq_refl (Some true)). Qed.
