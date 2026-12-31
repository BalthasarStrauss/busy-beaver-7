(* BSIM7_16940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8778611423989 ops=23373034 p=8 *)
Lemma bsim_16940_00 : halts (TM_from_str "1RB1LB_0RC1RG_1RD1LE_0LE---_1RA1LF_1RF0LC_0RA0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23373050). vm_cast_no_check (eq_refl (Some true)). Qed.
