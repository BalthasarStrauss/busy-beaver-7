(* BSIM7_4158.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4158) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15859982285480 ops=21095580 p=9 *)
Lemma bsim_4158_00 : halts (TM_from_str "1RB---_1LC1LE_0RD1RD_1LB0RC_1LF0LD_0LG1LA_1RB0LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21095596). vm_cast_no_check (eq_refl (Some true)). Qed.
