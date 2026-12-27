(* BSIM7_8111.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8111) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59807908612 ops=35787632 p=6 *)
Lemma bsim_8111_00 : halts (TM_from_str "1RB0RA_0LC1LB_1RF1LD_0LE1LA_0LF0RA_1RA1LG_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 35787648). vm_cast_no_check (eq_refl (Some true)). Qed.
