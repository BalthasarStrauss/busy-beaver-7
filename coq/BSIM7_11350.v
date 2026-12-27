(* BSIM7_11350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90385173279557 ops=46983028 p=7 *)
Lemma bsim_11350_00 : halts (TM_from_str "1RB1RF_1RC0RD_0LD---_1LE0LE_1RF1LE_1RA0RG_0RE1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 46983044). vm_cast_no_check (eq_refl (Some true)). Qed.
