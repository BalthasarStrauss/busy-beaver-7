(* BSIM7_17481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131168005650 ops=23060616 p=12 *)
Lemma bsim_17481_00 : halts (TM_from_str "1RB0LB_1LC0RG_0LC1LD_0LE0RA_1RF---_0RB0RA_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060632). vm_cast_no_check (eq_refl (Some true)). Qed.
