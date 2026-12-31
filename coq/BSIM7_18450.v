(* BSIM7_18450.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18450) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27131094304498 ops=23298342 p=12 *)
Lemma bsim_18450_00 : halts (TM_from_str "1RB0RA_1LC0LF_1RA1LD_1LE1RG_0LC1LE_---0RC_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
