(* BSIM7_14802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70812056683811 ops=25908783 p=12 *)
Lemma bsim_14802_00 : halts (TM_from_str "1RB0RA_1RC0LD_0RD0RB_1LE1LG_0LF0LE_1LB1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25908799). vm_cast_no_check (eq_refl (Some true)). Qed.
