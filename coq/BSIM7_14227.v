(* BSIM7_14227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47619587424085 ops=20895545 p=12 *)
Lemma bsim_14227_00 : halts (TM_from_str "1RB0RE_0LC0RG_---1LD_1RA0LD_1LF0LE_0LD1LB_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20895561). vm_cast_no_check (eq_refl (Some true)). Qed.
