(* BSIM7_9510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136083386061154 ops=42598115 p=12 *)
Lemma bsim_9510_00 : halts (TM_from_str "1RB1RE_0RC---_1LD1RF_1LE0RG_0LE0LA_1RD1LE_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598131). vm_cast_no_check (eq_refl (Some true)). Qed.
