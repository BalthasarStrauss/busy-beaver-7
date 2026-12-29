(* BSIM7_14141.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14141) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39251777262 ops=21081766 p=12 *)
Lemma bsim_14141_00 : halts (TM_from_str "1RB0RD_1RC1LE_0RD---_1LD0LB_1RF1LE_0LD0RG_1LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21081782). vm_cast_no_check (eq_refl (Some true)). Qed.
