(* BSIM7_9168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6649581183575 ops=32768276 p=4 *)
Lemma bsim_9168_00 : halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0RD0LB_1RB1RF_0RB1LF_0RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32768292). vm_cast_no_check (eq_refl (Some true)). Qed.
