(* BSIM7_12670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113208571719892 ops=27165601 p=12 *)
Lemma bsim_12670_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LE1LD_0LC1LA_1LF1RB_1RE1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27165617). vm_cast_no_check (eq_refl (Some true)). Qed.
