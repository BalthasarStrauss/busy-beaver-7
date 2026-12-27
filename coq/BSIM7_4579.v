(* BSIM7_4579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33891309119939 ops=28290900 p=12 *)
Lemma bsim_4579_00 : halts (TM_from_str "1RB1RB_0LC1LG_0RD1LD_1LE0RG_1LF---_1RF0LB_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28290916). vm_cast_no_check (eq_refl (Some true)). Qed.
