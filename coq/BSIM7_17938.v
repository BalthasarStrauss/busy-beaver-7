(* BSIM7_17938.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17938) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36088592216 ops=21030101 p=12 *)
Lemma bsim_17938_00 : halts (TM_from_str "1RB1RC_0LC0LE_1LD1LB_1RE0LF_1LG0RF_1RA0RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21030117). vm_cast_no_check (eq_refl (Some true)). Qed.
