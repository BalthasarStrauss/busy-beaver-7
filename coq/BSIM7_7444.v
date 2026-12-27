(* BSIM7_7444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42246114095949 ops=22237573 p=12 *)
Lemma bsim_7444_00 : halts (TM_from_str "1RB1RG_1RC0RF_1LD0RC_1RB0LE_0LC0LE_0RA1RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22237589). vm_cast_no_check (eq_refl (Some true)). Qed.
