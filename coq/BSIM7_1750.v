(* BSIM7_1750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194323818532 ops=25798216 p=12 *)
Lemma bsim_1750_00 : halts (TM_from_str "1RB0RD_0LC1LF_1RE0LD_1LE0LG_1LB0RA_1LC1LE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25798232). vm_cast_no_check (eq_refl (Some true)). Qed.
