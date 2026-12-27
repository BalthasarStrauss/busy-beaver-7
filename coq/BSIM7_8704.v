(* BSIM7_8704.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8704) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=748570484642499 ops=40431443 p=12 *)
Lemma bsim_8704_00 : halts (TM_from_str "1RB1LB_1LC0LF_0LG0LD_1RE1LE_0LB0RC_1RA0RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40431459). vm_cast_no_check (eq_refl (Some true)). Qed.
