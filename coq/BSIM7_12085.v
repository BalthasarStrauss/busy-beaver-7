(* BSIM7_12085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53323381802450 ops=21019591 p=12 *)
Lemma bsim_12085_00 : halts (TM_from_str "1RB0LF_1RC0LB_0RD---_1LE1RD_1LB0RF_1LB1RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21019607). vm_cast_no_check (eq_refl (Some true)). Qed.
