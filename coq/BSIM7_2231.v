(* BSIM7_2231.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2231) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122472505695 ops=31407478 p=8 *)
Lemma bsim_2231_00 : halts (TM_from_str "1RB1RE_0LC---_1LD1LC_1RA0LG_1LD0RF_1LB0RC_0LF1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31407494). vm_cast_no_check (eq_refl (Some true)). Qed.
