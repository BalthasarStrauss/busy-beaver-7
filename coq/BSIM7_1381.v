(* BSIM7_1381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961483086158 ops=23166352 p=12 *)
Lemma bsim_1381_00 : halts (TM_from_str "1RB0RF_0RC0RB_0RD1RD_1LE1RG_1LF0LE_1RA0LE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166368). vm_cast_no_check (eq_refl (Some true)). Qed.
