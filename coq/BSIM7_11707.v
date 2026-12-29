(* BSIM7_11707.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11707) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3847190201140 ops=22752598 p=4 *)
Lemma bsim_11707_00 : halts (TM_from_str "1RB0LG_1LC1LD_1RF1LA_0LE0RD_1LC0LC_---1RA_1LB1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22752614). vm_cast_no_check (eq_refl (Some true)). Qed.
