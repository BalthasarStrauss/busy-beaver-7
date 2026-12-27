(* BSIM7_5852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=364975646513778 ops=36336719 p=10 *)
Lemma bsim_5852_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD0RE_1LE---_0LF1LA_1LA0RG_1RA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36336735). vm_cast_no_check (eq_refl (Some true)). Qed.
