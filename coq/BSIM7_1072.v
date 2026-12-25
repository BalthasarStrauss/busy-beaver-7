(* BSIM7_1072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27805815534160 ops=20456449 p=12 *)
Lemma bsim_1072_00 : halts (TM_from_str "1RB0LD_1RC0LB_0RD1RG_1LE0RA_1LF0LE_1RD1RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20456465). vm_cast_no_check (eq_refl (Some true)). Qed.
