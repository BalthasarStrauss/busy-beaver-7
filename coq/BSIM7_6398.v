(* BSIM7_6398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=497177494075 ops=23218470 p=8 *)
Lemma bsim_6398_00 : halts (TM_from_str "1RB0RC_1RC1RG_1RD0LB_1LE0RC_1RD0LF_0LE1LA_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23218486). vm_cast_no_check (eq_refl (Some true)). Qed.
