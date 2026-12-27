(* BSIM7_2102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4241484157438 ops=29867720 p=8 *)
Lemma bsim_2102_00 : halts (TM_from_str "1RB0LE_0RC1LA_1LD0RD_1RC1RB_1LF1LG_0RF0LC_1LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29867736). vm_cast_no_check (eq_refl (Some true)). Qed.
