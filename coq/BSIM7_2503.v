(* BSIM7_2503.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2503) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=410118852516 ops=34411942 p=4 *)
Lemma bsim_2503_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LE0LD_1LE1LG_1LF0LB_1RA1LB_0LC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 34411958). vm_cast_no_check (eq_refl (Some true)). Qed.
