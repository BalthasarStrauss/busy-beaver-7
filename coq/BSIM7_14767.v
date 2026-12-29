(* BSIM7_14767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68696491352 ops=22514028 p=12 *)
Lemma bsim_14767_00 : halts (TM_from_str "1RB0RA_1LC0LE_1RE1LD_0LB0LF_0LB0RF_1RA0LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22514044). vm_cast_no_check (eq_refl (Some true)). Qed.
