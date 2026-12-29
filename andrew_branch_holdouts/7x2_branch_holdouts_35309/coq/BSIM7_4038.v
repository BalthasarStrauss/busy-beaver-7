(* BSIM7_4038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=381774955226934 ops=41480458 p=12 *)
Lemma bsim_4038_00 : halts (TM_from_str "1RB0RF_0RC1RD_1LD1RC_1LE0RB_1RA0LE_1RG1RE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41480474). vm_cast_no_check (eq_refl (Some true)). Qed.
