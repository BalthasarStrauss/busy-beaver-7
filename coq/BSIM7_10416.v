(* BSIM7_10416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156194307961 ops=44481800 p=12 *)
Lemma bsim_10416_00 : halts (TM_from_str "1RB0LF_0LC1RD_1LD1LB_1RB0RE_1RF1RG_1LC0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44481816). vm_cast_no_check (eq_refl (Some true)). Qed.
