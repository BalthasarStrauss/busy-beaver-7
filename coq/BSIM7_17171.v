(* BSIM7_17171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38596238395967 ops=23913116 p=12 *)
Lemma bsim_17171_00 : halts (TM_from_str "1RB0RA_0RC0LA_1LD0RC_0LE1LF_1RA0LC_1LE1LG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23913132). vm_cast_no_check (eq_refl (Some true)). Qed.
