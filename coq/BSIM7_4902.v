(* BSIM7_4902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123283201741 ops=24882666 p=10 *)
Lemma bsim_4902_00 : halts (TM_from_str "1RB0LE_0RC0RC_1RD1RC_1LA1RF_1LD1RD_---0RG_1LG0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24882682). vm_cast_no_check (eq_refl (Some true)). Qed.
