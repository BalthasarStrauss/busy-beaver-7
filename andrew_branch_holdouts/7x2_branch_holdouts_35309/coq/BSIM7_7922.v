(* BSIM7_7922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18233256491 ops=962005297 p=6 *)
Lemma bsim_7922_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1RE0RD_1RF0RB_1RA0RG_0RC1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 962005313). vm_cast_no_check (eq_refl (Some true)). Qed.
