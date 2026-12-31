(* BSIM7_17396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34906515666332 ops=21716795 p=12 *)
Lemma bsim_17396_00 : halts (TM_from_str "1RB1RG_1LC1RA_0LE1RD_0RB0RB_---1LF_1RC0LF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21716811). vm_cast_no_check (eq_refl (Some true)). Qed.
