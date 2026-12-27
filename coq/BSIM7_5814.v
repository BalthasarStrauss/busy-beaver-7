(* BSIM7_5814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21518512671364 ops=31256954 p=12 *)
Lemma bsim_5814_00 : halts (TM_from_str "1RB0LF_1RC0LA_1RD1RB_1RE1RG_1LF---_1LC1LA_0RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31256970). vm_cast_no_check (eq_refl (Some true)). Qed.
