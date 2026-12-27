(* BSIM7_1952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61032113791 ops=28188782 p=12 *)
Lemma bsim_1952_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RD_1RE1LD_0RG0LB_1RG0LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28188798). vm_cast_no_check (eq_refl (Some true)). Qed.
