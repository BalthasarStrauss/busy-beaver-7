(* BSIM7_12151.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12151) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10828473402414 ops=28971082 p=12 *)
Lemma bsim_12151_00 : halts (TM_from_str "1RB0LE_1LC0RA_1LE1LD_1RA0RD_1LA0LF_0LG0LA_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28971098). vm_cast_no_check (eq_refl (Some true)). Qed.
