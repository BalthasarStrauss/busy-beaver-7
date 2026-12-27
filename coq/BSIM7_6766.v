(* BSIM7_6766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63852871243745 ops=34796336 p=12 *)
Lemma bsim_6766_00 : halts (TM_from_str "1RB1LG_0RC0RF_1RD0LA_1LE1RB_1RC1LF_1RC---_0RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796352). vm_cast_no_check (eq_refl (Some true)). Qed.
