(* BSIM7_9511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123712176978848 ops=42598115 p=12 *)
Lemma bsim_9511_00 : halts (TM_from_str "1RB1RF_0RC---_1LD1RE_1LC0RG_1RD1LF_1RB0LF_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598131). vm_cast_no_check (eq_refl (Some true)). Qed.
