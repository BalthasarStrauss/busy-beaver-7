(* BSIM7_2039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120740420150112 ops=29315545 p=12 *)
Lemma bsim_2039_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LE0RD_0LF1LA_1LD1LE_0RA0LC_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29315561). vm_cast_no_check (eq_refl (Some true)). Qed.
