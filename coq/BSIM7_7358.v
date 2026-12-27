(* BSIM7_7358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203502417261 ops=20797193 p=9 *)
Lemma bsim_7358_00 : halts (TM_from_str "1RB0RC_1RC0RB_1LC1LD_0LE1LA_0LF---_0LG0RG_1LB1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20797209). vm_cast_no_check (eq_refl (Some true)). Qed.
