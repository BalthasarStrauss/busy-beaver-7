(* BSIM7_14617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32980669251613 ops=25445380 p=12 *)
Lemma bsim_14617_00 : halts (TM_from_str "1RB0LB_0RC1RA_1RD0LE_1LC0RG_1LF0LC_0LB0LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25445396). vm_cast_no_check (eq_refl (Some true)). Qed.
