(* BSIM7_17666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36388023540501 ops=24845160 p=12 *)
Lemma bsim_17666_00 : halts (TM_from_str "1RB0RE_1RC1LE_0RD---_1RE1RF_0LB1LE_1RG0RG_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24845176). vm_cast_no_check (eq_refl (Some true)). Qed.
