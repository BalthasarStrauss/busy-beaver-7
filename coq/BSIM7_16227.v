(* BSIM7_16227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16028154042859 ops=20978855 p=7 *)
Lemma bsim_16227_00 : halts (TM_from_str "1RB0LA_0RC0RE_1LC1RD_0RF1LE_1RG0LA_1RA0RB_0LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20978871). vm_cast_no_check (eq_refl (Some true)). Qed.
