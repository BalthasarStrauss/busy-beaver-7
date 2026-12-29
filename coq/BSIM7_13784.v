(* BSIM7_13784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16028154042859 ops=20978855 p=7 *)
Lemma bsim_13784_00 : halts (TM_from_str "1RB0LA_0RC0RF_1LC1RD_0RE1LA_1RA0RB_1RG0LA_0LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20978871). vm_cast_no_check (eq_refl (Some true)). Qed.
