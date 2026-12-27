(* BSIM7_10556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040439524013 ops=22244972 p=12 *)
Lemma bsim_10556_00 : halts (TM_from_str "1RB0LE_1RC0LB_0RD0RF_1LD1RE_1RA0LF_---1RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22244988). vm_cast_no_check (eq_refl (Some true)). Qed.
