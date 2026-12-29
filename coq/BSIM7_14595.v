(* BSIM7_14595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131113324094 ops=23298342 p=12 *)
Lemma bsim_14595_00 : halts (TM_from_str "1RB0RA_1LC0LF_1RA1LD_1LE1LG_0LC1RD_---0RC_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
