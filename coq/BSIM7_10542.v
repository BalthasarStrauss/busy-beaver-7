(* BSIM7_10542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32038083007792 ops=21190171 p=12 *)
Lemma bsim_10542_00 : halts (TM_from_str "1RB1RE_0LC0RF_1LD1LC_1RA0LC_0RD1LF_0LE1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21190187). vm_cast_no_check (eq_refl (Some true)). Qed.
