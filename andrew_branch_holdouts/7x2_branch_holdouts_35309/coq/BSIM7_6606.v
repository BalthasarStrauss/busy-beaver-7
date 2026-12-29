(* BSIM7_6606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11486059800 ops=131063821 p=12 *)
Lemma bsim_6606_00 : halts (TM_from_str "1RB1RD_1LC1RF_1RA0LD_1RE0LB_0RC0RG_1RB0RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 131063837). vm_cast_no_check (eq_refl (Some true)). Qed.
