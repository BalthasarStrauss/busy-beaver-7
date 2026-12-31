(* BSIM7_17641.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17641) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113227213900281 ops=22270348 p=10 *)
Lemma bsim_17641_00 : halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_1RE0LC_0RE1RF_0LG---_1RA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22270364). vm_cast_no_check (eq_refl (Some true)). Qed.
