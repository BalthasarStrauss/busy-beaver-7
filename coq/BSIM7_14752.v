(* BSIM7_14752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35786181732 ops=20510643 p=12 *)
Lemma bsim_14752_00 : halts (TM_from_str "1RB1LE_1RC0LD_1RD0LD_0LA0RF_0LB0LF_1LG0RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20510659). vm_cast_no_check (eq_refl (Some true)). Qed.
