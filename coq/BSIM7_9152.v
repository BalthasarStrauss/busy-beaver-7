(* BSIM7_9152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36107212360471 ops=30741124 p=10 *)
Lemma bsim_9152_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_0RF0RE_1RF1RG_1RA0RB_1RA1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30741140). vm_cast_no_check (eq_refl (Some true)). Qed.
