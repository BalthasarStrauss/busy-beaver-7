(* BSIM7_13114.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=381482225666 ops=20781386 p=9 *)
Lemma bsim_13114_00 : halts (TM_from_str "1RB0LG_1RC1RE_1LD1LF_1LA1LB_0LF0RF_0LD0RB_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20781402). vm_cast_no_check (eq_refl (Some true)). Qed.
