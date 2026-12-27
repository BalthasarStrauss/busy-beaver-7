(* BSIM7_9966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193200311810 ops=43552936 p=6 *)
Lemma bsim_9966_00 : halts (TM_from_str "1RB0LG_1RC1LG_0LD---_1RF1LE_1LD0LB_1RA0RF_1LA0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 43552952). vm_cast_no_check (eq_refl (Some true)). Qed.
