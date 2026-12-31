(* BSIM7_16814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140859664833 ops=23040513 p=10 *)
Lemma bsim_16814_00 : halts (TM_from_str "1RB1RD_1RC0RB_0LD0RE_1RF0LC_1LC1RA_1RA1RG_1LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23040529). vm_cast_no_check (eq_refl (Some true)). Qed.
