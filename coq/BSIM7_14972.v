(* BSIM7_14972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55979614466754 ops=24646790 p=12 *)
Lemma bsim_14972_00 : halts (TM_from_str "1RB1LA_1RC0RG_1LD0RE_0RA0LE_1LD1RF_0LD---_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24646806). vm_cast_no_check (eq_refl (Some true)). Qed.
