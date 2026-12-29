(* BSIM7_14176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69787601845 ops=24266451 p=9 *)
Lemma bsim_14176_00 : halts (TM_from_str "1RB1LF_0RC1RE_1LD1RC_1LE1RF_1RA0LE_---0RG_1RD0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24266467). vm_cast_no_check (eq_refl (Some true)). Qed.
