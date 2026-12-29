(* BSIM7_14327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45962727434659 ops=21402805 p=7 *)
Lemma bsim_14327_00 : halts (TM_from_str "1RB1LB_1RC0LB_0RD1RF_1LD1RE_0RA1LB_---0RG_0RD1RA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21402821). vm_cast_no_check (eq_refl (Some true)). Qed.
