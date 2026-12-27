(* BSIM7_11039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33913864908796 ops=23298342 p=12 *)
Lemma bsim_11039_00 : halts (TM_from_str "1RB0RA_1LC0LF_1RA1LD_1RE1LG_0LC1LE_---0RC_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
