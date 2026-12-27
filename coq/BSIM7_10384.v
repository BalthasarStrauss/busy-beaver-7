(* BSIM7_10384.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10384) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34910514433 ops=44307992 p=8 *)
Lemma bsim_10384_00 : halts (TM_from_str "1RB0RF_0RC1LG_1LD0LE_1RE---_1RA0LF_0RD0LG_1LE1LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44308008). vm_cast_no_check (eq_refl (Some true)). Qed.
