(* BSIM7_13364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6735209769062 ops=27243952 p=12 *)
Lemma bsim_13364_00 : halts (TM_from_str "1RB0LE_1RC1RF_1RD---_1LA0RA_1LA1RD_1RG0RE_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27243968). vm_cast_no_check (eq_refl (Some true)). Qed.
