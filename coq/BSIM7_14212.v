(* BSIM7_14212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44020882035133 ops=24604420 p=10 *)
Lemma bsim_14212_00 : halts (TM_from_str "1RB0RF_1RC1LG_1LD0RE_---1LE_1LF0LB_1RA1RF_0LD1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24604436). vm_cast_no_check (eq_refl (Some true)). Qed.
