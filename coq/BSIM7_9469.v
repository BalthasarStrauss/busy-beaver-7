(* BSIM7_9469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45589218338879 ops=42555526 p=12 *)
Lemma bsim_9469_00 : halts (TM_from_str "1RB1RA_0RC0RG_1RD1LE_0LE---_1LF1LE_0RA0LE_0RF1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42555542). vm_cast_no_check (eq_refl (Some true)). Qed.
