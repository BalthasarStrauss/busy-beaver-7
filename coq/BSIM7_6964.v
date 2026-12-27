(* BSIM7_6964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34223570180175 ops=24479006 p=12 *)
Lemma bsim_6964_00 : halts (TM_from_str "1RB---_1RC0LD_1RD0RG_1LE1RF_1LC0LE_0RC1RA_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24479022). vm_cast_no_check (eq_refl (Some true)). Qed.
