(* BSIM7_9509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123712165491540 ops=42598115 p=12 *)
Lemma bsim_9509_00 : halts (TM_from_str "1RB0LD_0RC---_1LC1RD_1RF1LE_1RB0LE_1LC0RG_0RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598131). vm_cast_no_check (eq_refl (Some true)). Qed.
