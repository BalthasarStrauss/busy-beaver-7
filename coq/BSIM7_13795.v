(* BSIM7_13795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38762169020462 ops=21872862 p=7 *)
Lemma bsim_13795_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_0LG0LE_0RF---_1LC1RD_0LF1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21872878). vm_cast_no_check (eq_refl (Some true)). Qed.
