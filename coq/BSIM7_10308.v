(* BSIM7_10308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=411684764425108 ops=43994077 p=12 *)
Lemma bsim_10308_00 : halts (TM_from_str "1RB1RG_1RC1RD_1LC0RB_1RE1RA_1LF0LD_0LA0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43994093). vm_cast_no_check (eq_refl (Some true)). Qed.
