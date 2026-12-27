(* BSIM7_3247.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3247) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=29739314741141 ops=30514086 p=12 *)
Lemma bsim_3247_00 : ~ halts (TM_from_str "1RB1RE_1RC1LB_1LD1RG_1RB0LE_0LD0RF_1LE---_0RA1RB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 30514102). vm_cast_no_check (eq_refl (Some false)). Qed.
