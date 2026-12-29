(* BSIM7_6211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1000549892576739 ops=103223902 p=9 *)
Lemma bsim_6211_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LE_0LC---_0LF0RF_0RG0LA_1LA1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 103223918). vm_cast_no_check (eq_refl (Some true)). Qed.
