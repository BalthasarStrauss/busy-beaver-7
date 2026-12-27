(* BSIM7_5324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18414132229 ops=34320547 p=12 *)
Lemma bsim_5324_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD1RC_0RB1LE_0LF0LD_1LC0RB_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34320563). vm_cast_no_check (eq_refl (Some true)). Qed.
