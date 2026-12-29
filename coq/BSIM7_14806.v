(* BSIM7_14806.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14806) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77052572460806 ops=25912330 p=7 *)
Lemma bsim_14806_00 : halts (TM_from_str "1RB1LE_1LC0RB_1RD0LD_0LE1RG_0LF1LC_1LA1LF_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25912346). vm_cast_no_check (eq_refl (Some true)). Qed.
