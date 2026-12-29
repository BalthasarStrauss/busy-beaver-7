(* BSIM7_6563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=500375009673051 ops=114640043 p=12 *)
Lemma bsim_6563_00 : halts (TM_from_str "1RB0LD_1RC---_1RD1RG_1LE1RF_1RG1LD_0RA0LE_0RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 114640059). vm_cast_no_check (eq_refl (Some true)). Qed.
