(* BSIM7_2264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144337252835943 ops=31684020 p=12 *)
Lemma bsim_2264_00 : halts (TM_from_str "1RB1RD_1LC0RF_1RD0LC_0LE0RA_0RC1LC_1LC1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31684036). vm_cast_no_check (eq_refl (Some true)). Qed.
