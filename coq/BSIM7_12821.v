(* BSIM7_12821.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12821) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20177916030 ops=25905480 p=12 *)
Lemma bsim_12821_00 : halts (TM_from_str "1RB0RA_1LC1RA_0RB0LD_1LB0LE_0LG1LF_1LC1LA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25905496). vm_cast_no_check (eq_refl (Some true)). Qed.
