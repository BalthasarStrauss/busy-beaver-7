(* BSIM7_5171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76777927724473 ops=31179918 p=12 *)
Lemma bsim_5171_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LG0LD_1RD1LE_1RF1LF_1RC0LB_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31179934). vm_cast_no_check (eq_refl (Some true)). Qed.
